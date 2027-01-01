// SIGILL. HarmonyOS and our drivers are built for newer ARM than some phones have (ARMv8.0: no LSE atomics, no pointer authentication): the processor
// raises SIGILL at such an instruction. Here it is named in rt.log with its place. Also the way out for the stale signatures of Huawei's 5.10 kernels (see pac_trap in main.cc).
#include "rt.h"
#include "ill.h"
u32 ill_miss;
enum{ MISS_LSE=1,MISS_PAC=2,MISS_PACG=4 };
extern "C" void rt_sigreturn();
static bool kread(u64 ad,void*out,u64 n){ int p[2]={-1,-1}; if(ad<4096||sc(59,(u64)p,02000000))return false; bool ok=sc(N_write,p[1],ad,n)==(i64)n&&sc(N_read,p[0],(u64)out,n)==(i64)n; sc(N_close,p[0]); sc(N_close,p[1]); return ok; }
static inline u64 xpac(u64 p){ register u64 r asm("x30")=p; asm volatile("hint #7":"+r"(r)); return r; }
// ---- which instruction ---- only for the log
static const char*kind(u32 n){
  if(((n&0x3f200c00u)==0x38200000u&&((n>>12)&15)<=8)||(n&0x3fa07c00u)==0x08a07c00u||(n&0xbfa07c00u)==0x08207c00u)return "LSE";
  if((n&0xffffc000u)==0xdac10000u||(n&0xfffffbe0u)==0xdac143e0u||(n&0xffe0fc00u)==0x9ac03000u||(n&0xfefff800u)==0xd61f0800u||(n&0xfefff800u)==0xd63f0800u||n==0xd65f0bffu||n==0xd65f0fffu||(n&0xff200400u)==0xf8200400u)return "PAC";
  if((n&0x3ffffc00u)==0x38bfc000u||(n&0x3f200c00u)==0x19000000u)return "RCPC";
  if((n&0xfffffc00u)==0x1e7e0000u)return "JSCVT";
  if(((n&0x5e000000u)==0x1e000000u&&((n>>22)&3)==3)||(n&0x9f60c400u)==0x0e400400u||(n&0x9f7e0c00u)==0x0e780800u||(n&0xdf60c400u)==0x5e400400u||(n&0xdf7e0c00u)==0x5e780800u||(n&0xbff8fc00u)==0x0f00fc00u
     ||((n&0x9fc00400u)==0x0f000000u&&(((n>>12)&15)==1||((n>>12)&15)==5||((n>>12)&15)==9)))return "FP16";
  if((n&0x9fe0fc00u)==0x0e809400u||(n&0x9fc0f400u)==0x0f80e000u)return "DotProd";
  if((n&0x1e000000u)==0x04000000u)return "SVE";
  if((n&0xfff00000u)==0xd5300000u)return "sysreg";
  return "unknown"; }
// ---- where ---- the line of /proc/self/maps that holds pc: which file, and how far into it
static u64 hexnum(const char*&p){ u64 v=0; for(;;p++){ int d=*p>='0'&&*p<='9'?*p-'0':*p>='a'&&*p<='f'?*p-'a'+10:-1; if(d<0)return v; v=v*16+d; } }
static void place(u64 pc,char*name,int cap,u64&off){ memcpy(name,"?",2); off=0; i64 f=sc(N_openat,-100,(u64)"/proc/self/maps",02000000); if(f<0)return; char in[512],line[400]; int n=0; i64 r;
  while((r=sc(N_read,f,(u64)in,sizeof in))>0)for(i64 i=0;i<r;i++){ if(in[i]!='\n'){ if(n<(int)sizeof line-1)line[n++]=in[i]; continue; } line[n]=0; n=0;
    const char*p=line; u64 lo=hexnum(p); if(*p++!='-')continue; u64 hi=hexnum(p); if(pc<lo||pc>=hi)continue;
    p++; while(*p&&*p!=' ')p++; p++; u64 at=hexnum(p); for(int k=0;k<2;k++){ while(*p==' ')p++; while(*p&&*p!=' ')p++; } while(*p==' ')p++;
    if(!*p)p="anonymous memory"; if(rootlen&&pre(p,root)&&p[rootlen]=='/')p+=rootlen; int l=strlen(p); if(l>=cap)l=cap-1; memcpy(name,p,l); name[l]=0; off=pc-lo+at; sc(N_close,f); return; }
  sc(N_close,f); }
static void tell(u32 insn,u64 pc){ static u32 told; if(__atomic_fetch_add(&told,1,__ATOMIC_RELAXED)>=8)return; char where[256]; u64 off; place(pc,where,sizeof where,off);
  say("msh: ill %s insn=%x at %s+0x%x pc=%x prog=%s pid=%d\n",kind(insn),(u64)insn,where,off,pc,prog?prog:"?",(u64)sc(N_getpid)); }
// ---- the guest's own action ---- The kernel's one for SIGILL stays ours; what HarmonyOS asks for is kept here and gets every SIGILL that is not ours, on the same
// frame, with the same siginfo and registers. Of its flags, the alternate stack and the restart of calls have to be the kernel's too.
static Ksa guest;
enum:u64{ SA_SIGINFO_=4,SA_RESTORER_=0x04000000,SA_ONSTACK_=0x08000000,SA_RESTART_=0x10000000,SA_NODEFER_=0x40000000,SA_RESETHAND_=0x80000000 };
static void on_ill(int sig,Info*i,Uc*u);
static void arm(){ Ksa a={(void*)on_ill,SA_SIGINFO_|SA_NODEFER_|SA_RESTORER_|(guest.flags&(SA_ONSTACK_|SA_RESTART_)),(void*)rt_sigreturn,0}; sc(N_sigaction,4,(u64)&a,0,8); }   // NODEFER: a handler of the guest may use these instructions itself
long ill_sigaction(u64 act,u64 old,u64 size,bool mine){ if(size!=8)return -EINVAL; Ksa a; if(act)memcpy(&a,(void*)act,sizeof a); if(old)memcpy((void*)old,&guest,sizeof guest); if(act&&mine){ guest=a; arm(); } return 0; }
static void pass(int sig,Info*i,Uc*u){ const Ksa g=guest; const u64 h=(u64)g.h;
  if(h==1&&i->code<=0)return;   // ignored, and sent by a program
  if(h<=1){ Ksa d={0,0,0,0}; sc(N_sigaction,(u64)sig,(u64)&d,0,8); if(i->code<=0){ sc(N_tgkill,(u64)sc(N_getpid),(u64)sc(N_gettid),(u64)sig); } return; }   // an instruction comes again by itself and ends the program at its place
  if(g.flags&SA_RESETHAND_)guest.h=0;
  const u64 m=g.mask&~keep_sigs(); if(m)sc(N_sigprocmask,0,(u64)&m,0,8);   // until it returns: sigreturn puts the mask back
  ((void(*)(int,Info*,Uc*))g.h)(sig,i,u); }
// ---- the signal ----
static void on_ill(int sig,Info*i,Uc*u){
  u32 insn=0xffffffffu; const bool read=i->code>0&&!(u->pc&3)&&kread(u->pc,&insn,4);
  if(read&&pac_trap&&i->code==2){
    u64 orig_pc=u->pc; bool hit=true;
    if(insn==0xd50323ffu||insn==0xd50323bfu||insn==0xd50323dfu||insn==0xd503239fu){ u->x[30]=xpac(u->x[30]); u->pc+=4; }
    else if(insn==0xd50321dfu||insn==0xd503219fu){ u->x[17]=xpac(u->x[17]); u->pc+=4; }
    else if(insn==0xd65f0fffu||insn==0xd65f0bffu){ u->x[30]=xpac(u->x[30]); u->pc=u->x[30]; }
    else if((insn&0xfffff000u)==0xdac11000u||(insn&0xfffff3e0u)==0xdac133e0u){ u32 rd=insn&31; if(rd<31)u->x[rd]=xpac(u->x[rd]); u->pc+=4; }
    else hit=false;
    if(hit){ u->pstate&=~(3ul<<10); static u32 nf; if(__atomic_fetch_add(&nf,1,__ATOMIC_RELAXED)<4)say("msh: fpac-fix prog=%s pid=%d pc=%x\n",prog?prog:"?",(u64)sc(N_getpid),orig_pc); return; }
  }
  if(read&&ill_miss)tell(insn,u->pc);
  pass(sig,i,u); }
void install_sigill(){ arm(); u64 m=1ul<<3; sc(N_sigprocmask,1,(u64)&m,0,8); }
void ill_setup(u64 hwcap){ ill_miss=(hwcap&(1ul<<8)?0:MISS_LSE)|(hwcap&(1ul<<30)?0:MISS_PAC)|(hwcap&(1ul<<31)?0:MISS_PACG); if(ill_miss)install_sigill(); }
