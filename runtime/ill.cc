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
enum{ K_LSE,K_PAC,K_RCPC,K_JSCVT,K_FP16,K_DOT,K_SVE,K_SYSREG,K_OTHER };
static const char*const names[]={"LSE","PAC","RCPC","JSCVT","FP16","DotProd","SVE","sysreg","unknown"};
static int kind(u32 n){
  if(((n&0x3f200c00u)==0x38200000u&&((n>>12)&15)<=8)||(n&0x3fa07c00u)==0x08a07c00u||(n&0xbfa07c00u)==0x08207c00u)return K_LSE;
  if((n&0xffffc000u)==0xdac10000u||(n&0xfffffbe0u)==0xdac143e0u||(n&0xffe0fc00u)==0x9ac03000u||(n&0xfefff800u)==0xd61f0800u||(n&0xfefff800u)==0xd63f0800u||n==0xd65f0bffu||n==0xd65f0fffu||(n&0xff200400u)==0xf8200400u)return K_PAC;
  if((n&0x3ffffc00u)==0x38bfc000u||(n&0x3f200c00u)==0x19000000u)return K_RCPC;
  if((n&0xfffffc00u)==0x1e7e0000u)return K_JSCVT;
  if(((n&0x5e000000u)==0x1e000000u&&((n>>22)&3)==3)||(n&0x9f60c400u)==0x0e400400u||(n&0x9f7e0c00u)==0x0e780800u||(n&0xdf60c400u)==0x5e400400u||(n&0xdf7e0c00u)==0x5e780800u||(n&0xbff8fc00u)==0x0f00fc00u
     ||((n&0x9fc00400u)==0x0f000000u&&(((n>>12)&15)==1||((n>>12)&15)==5||((n>>12)&15)==9)))return K_FP16;
  if((n&0x9fe0fc00u)==0x0e809400u||(n&0x9fc0f400u)==0x0f80e000u)return K_DOT;
  if((n&0x1e000000u)==0x04000000u)return K_SVE;
  if((n&0xfff00000u)==0xd5300000u)return K_SYSREG;
  return K_OTHER; }
// ---- where ---- the line of /proc/self/maps that holds pc: which file, and how far into it
static u64 hexnum(const char*&p){ u64 v=0; for(;;p++){ int d=*p>='0'&&*p<='9'?*p-'0':*p>='a'&&*p<='f'?*p-'a'+10:-1; if(d<0)return v; v=v*16+d; } }
static void place(u64 pc,char*name,int cap,u64&off){ memcpy(name,"?",2); off=0; i64 f=sc(N_openat,-100,(u64)"/proc/self/maps",02000000); if(f<0)return; char in[512],line[400]; int n=0; i64 r;
  while((r=sc(N_read,f,(u64)in,sizeof in))>0)for(i64 i=0;i<r;i++){ if(in[i]!='\n'){ if(n<(int)sizeof line-1)line[n++]=in[i]; continue; } line[n]=0; n=0;
    const char*p=line; u64 lo=hexnum(p); if(*p++!='-')continue; u64 hi=hexnum(p); if(pc<lo||pc>=hi)continue;
    p++; while(*p&&*p!=' ')p++; p++; u64 at=hexnum(p); for(int k=0;k<2;k++){ while(*p==' ')p++; while(*p&&*p!=' ')p++; } while(*p==' ')p++;
    if(!*p)p="anonymous memory"; if(rootlen&&pre(p,root)&&p[rootlen]=='/')p+=rootlen; int l=strlen(p); if(l>=cap)l=cap-1; memcpy(name,p,l); name[l]=0; off=pc-lo+at; sc(N_close,f); return; }
  sc(N_close,f); }
// Of what is done here the first of each kind in each process, and the count now and then; of the rest the first four.
static void tell(u32 insn,u64 pc,bool done){ static u64 traps; static u32 kinds,left; const int k=kind(insn);
  if(done){ const u64 t=__atomic_add_fetch(&traps,1,__ATOMIC_RELAXED); if(t>=4096&&!(t&(t-1))&&!(__builtin_ctzl(t)&3))say("msh: ill %d traps so far, prog=%s pid=%d\n",t,prog?prog:"?",(u64)sc(N_getpid));
    if(__atomic_fetch_or(&kinds,1u<<k,__ATOMIC_RELAXED)&1u<<k)return; } else if(__atomic_fetch_add(&left,1,__ATOMIC_RELAXED)>=4)return;
  char where[256]; u64 off; place(pc,where,sizeof where,off);
  say("msh: ill %s %s insn=%x at %s+0x%x pc=%x prog=%s pid=%d\n",names[k],done?"done":"NOT DONE",(u64)insn,where,off,pc,prog?prog:"?",(u64)sc(N_getpid)); }
// ---- atomics ---- ARMv8.1's are done with the exclusive loads and stores of 8.0, always with the strongest order there is. One block of assembly each: nothing
// may touch memory between the load and the store. lg: 0 to 3 for 1 to 8 bytes. Gives what was there; it has been replaced if that equals e.
static u64 cas(u64 a,u64 e,u64 d,int lg){ u64 o; u32 fail;
#define CAS(s,w) asm volatile("1: ldaxr" s " %" w "0,[%2]\n cmp %" w "0,%" w "3\n b.ne 2f\n stlxr" s " %w1,%" w "4,[%2]\n cbnz %w1,1b\n b 3f\n2: clrex\n3: dmb ish":"=&r"(o),"=&r"(fail):"r"(a),"r"(e),"r"(d):"memory","cc")
  switch(lg){ case 0: CAS("b","w"); break; case 1: CAS("h","w"); break; case 2: CAS("","w"); break; default: CAS("","x"); }
#undef CAS
  return o; }
// two words of 4 or 8 bytes; e becomes what was there. A pair of 8 bytes is only known to have been read as one once it has been stored, so it is written back where it differs
static void casp(u64 a,u64*e,const u64*d,bool wide){ u64 o0,o1; u32 fail;
#define CASP(w) asm volatile("1: ldaxp %" w "0,%" w "1,[%3]\n cmp %" w "0,%" w "4\n ccmp %" w "1,%" w "5,#0,eq\n b.ne 2f\n stlxp %w2,%" w "6,%" w "7,[%3]\n cbnz %w2,1b\n b 3f\n2: stlxp %w2,%" w "0,%" w "1,[%3]\n cbnz %w2,1b\n3: dmb ish":"=&r"(o0),"=&r"(o1),"=&r"(fail):"r"(a),"r"(e[0]),"r"(e[1]),"r"(d[0]),"r"(d[1]):"memory","cc")
  if(wide)CASP("x"); else CASP("w");
#undef CASP
  e[0]=o0; e[1]=o1; }
// what LDADD, LDCLR, LDEOR, LDSET, LDSMAX, LDSMIN, LDUMAX, LDUMIN and SWP leave in memory
static u64 result(u32 op,u64 old,u64 v,int lg){ const int up=64-(8<<lg); const i64 a=(i64)(old<<up),b=(i64)(v<<up);
  switch(op){ case 0: return old+v; case 1: return old&~v; case 2: return old^v; case 3: return old|v; case 4: return a>b?old:v; case 5: return a<b?old:v; case 6: return old>v?old:v; case 7: return old<v?old:v; default: return v; } }
// ---- doing it ---- on the interrupted registers; false: not one of ours
static bool emulate(u32 n,Uc*u){
  const u32 rd=n&31,rn=(n>>5)&31,rm=(n>>16)&31;
  auto reg=[&](u32 r){ return r<31?u->x[r]:0ul; };      // register 31 is zero here
  auto base=[&](u32 r){ return r<31?u->x[r]:u->sp; };   // and the stack pointer here
  auto set=[&](u32 r,u64 v){ if(r<31)u->x[r]=v; };
  // Pointer authentication outside the hint space (that part does nothing by itself on an older processor). Nothing is signed, so there is nothing to check or strip.
  if(ill_miss&MISS_PAC){
    if(((n&0xffffc000u)==0xdac10000u&&(!(n&0x2000u)||rn==31))||(n&0xfffffbe0u)==0xdac143e0u){ u->pc+=4; return true; }   // pac*, aut*, xpac*
    if(n==0xd65f0bffu||n==0xd65f0fffu){ u->pc=u->x[30]; return true; }                                                  // retaa, retab
    if((n&0xfffff81fu)==0xd61f081fu||(n&0xfffff800u)==0xd71f0800u){ u->pc=reg(rn); return true; }                          // braa*, brab*
    if((n&0xfffff81fu)==0xd63f081fu||(n&0xfffff800u)==0xd73f0800u){ const u64 to=reg(rn); u->x[30]=u->pc+4; u->pc=to; return true; }   // blraa*, blrab*
    if((n&0xff200400u)==0xf8200400u){ const i64 off=(i64)((u64)(((n>>22)&1)<<9|((n>>12)&511))<<54)>>51;                    // ldraa, ldrab: 10 bits with sign, times 8
      const u64 a=base(rn)+off; set(rd,*(const u64*)a); if(n&0x800u){ if(rn<31)u->x[rn]=a; else u->sp=a; } u->pc+=4; return true; }
  }
  if(ill_miss&MISS_LSE){
    const int lg=n>>30; const u64 mask=~0ul>>(64-(8<<lg));
    if((n&0x3f200c00u)==0x38200000u&&((n>>12)&15)<=8){ const u32 op=(n>>12)&15; const u64 a=base(rn),v=reg(rm)&mask; u64 old=0;   // ld<op>, st<op>, swp
      for(;;){ const u64 seen=cas(a,old,result(op,old,v,lg)&mask,lg); if(seen==old)break; old=seen; } set(rd,old); u->pc+=4; return true; }
    if((n&0x3fa07c00u)==0x08a07c00u){ set(rm,cas(base(rn),reg(rm)&mask,reg(rd)&mask,lg)); u->pc+=4; return true; }   // cas
    if((n&0xbfa17c01u)==0x08207c00u){ const bool wide=n&0x40000000u; const u64 m=wide?~0ul:0xfffffffful; u64 e[2]={reg(rm)&m,reg(rm+1)&m}; const u64 d[2]={reg(rd)&m,reg(rd+1)&m};   // casp
      casp(base(rn),e,d,wide); set(rm,e[0]); set(rm+1,e[1]); u->pc+=4; return true; }
  }
  // pacga: a sum over two registers that programs compare with an earlier one. The same for the same two, in every process; the low half is zero as on the processor.
  if((ill_miss&MISS_PACG)&&(n&0xffe0fc00u)==0x9ac03000u){ u64 h=(reg(rn)^0x6a09e667f3bcc908ul)*0x9e3779b97f4a7c15ul; h=(h^(h>>29)^base(rm))*0xbf58476d1ce4e5b9ul; h^=h>>31; set(rd,h&0xffffffff00000000ul); u->pc+=4; return true; }
  return false; }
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
  if(read&&ill_miss){ const u64 at=u->pc; const bool done=emulate(insn,u); tell(insn,at,done); if(done){ u->pstate&=~(3ul<<10); return; } }   // (BTYPE: as after a branch that BTI lets through)
  pass(sig,i,u); }
void install_sigill(){ arm(); u64 m=1ul<<3; sc(N_sigprocmask,1,(u64)&m,0,8); }
void ill_setup(u64 hwcap){ ill_miss=(hwcap&(1ul<<8)?0:MISS_LSE)|(hwcap&(1ul<<30)?0:MISS_PAC)|(hwcap&(1ul<<31)?0:MISS_PACG); if(ill_miss)install_sigill(); }
