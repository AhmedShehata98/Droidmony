// runtime/ill.cc: do the instructions it does give what the processor would? Each is run for real here and compared with a model, so on a processor with LSE and
// pointer authentication this checks the model and on one without them the runtime. `sh tests/ill.sh` does both with QEMU. Three ways to run it:
//   ill                  takes SIGILL itself, with runtime/ill.cc linked in (on the computer, or from adb's shell)
//   ill guest            as a program under the runtime (msh ROOT /ill ill guest), which takes SIGILL
//   ill guest signals    the same, and the guest's own sigaction(SIGILL); needs the runtime's seccomp filter, so not under QEMU
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#include "../runtime/ill.h"
typedef unsigned long u64; typedef long i64; typedef unsigned int u32;

// ---- what runtime/ill.cc takes from the rest of the runtime ----
int trace,rootlen; char root[256]; const char*prog="ill"; bool pac_trap;
static char said[65536]; static int nsaid;
void say(const char*f,...){ char g[256]; int k=0; for(;*f&&k<250;f++){ g[k++]=*f; if(*f=='%'&&(f[1]=='d'||f[1]=='x'))g[k++]='l'; } g[k]=0; va_list a; va_start(a,f); int n=vsnprintf(said+nsaid,sizeof said-nsaid,g,a); va_end(a); if(n>0&&nsaid+n<(int)sizeof said)nsaid+=n; }
asm(".text\n.global rt_sigreturn\nrt_sigreturn: mov x8,#139\n svc #0\n");

static int bad; static long tried;
static void is(bool ok,const char*f,...){ tried++; if(ok||bad++>=20)return; va_list a; va_start(a,f); printf("WRONG: "); vprintf(f,a); printf("\n"); va_end(a); }

// ---- atomics ----
typedef u64 (*Rmw)(void*,u64);
#define W(ins) [](void*p,u64 v)->u64{ u64 o; asm volatile(".arch_extension lse\n" ins " %w1,%w0,[%2]":"=&r"(o):"r"(v),"r"(p):"memory"); return o; }
#define X(ins) [](void*p,u64 v)->u64{ u64 o; asm volatile(".arch_extension lse\n" ins " %x1,%x0,[%2]":"=&r"(o):"r"(v),"r"(p):"memory"); return o; }
#define ORDER(b,o) W(b o "b"),W(b o "h"),W(b o),X(b o)
#define OP(b) { ORDER(b,""),ORDER(b,"a"),ORDER(b,"l"),ORDER(b,"al") }
static const Rmw rmw[9][16]={ OP("ldadd"),OP("ldclr"),OP("ldeor"),OP("ldset"),OP("ldsmax"),OP("ldsmin"),OP("ldumax"),OP("ldumin"),OP("swp") };
static const char*const opname[]={"ldadd","ldclr","ldeor","ldset","ldsmax","ldsmin","ldumax","ldumin","swp"};
static const u64 vals[]={0,1,0x7f,0x80,0xff,0x7fff,0x8000,0xffff,0x7fffffff,0x80000000,0xffffffff,0x7ffffffffffffffful,0x8000000000000000ul,~0ul,0x0123456789abcdeful,0xfedcba9876543210ul};
static u64 mask_of(int lg){ return lg==3?~0ul:(1ul<<(8<<lg))-1; }
static i64 sext(u64 v,int lg){ switch(lg){ case 0: return (signed char)v; case 1: return (short)v; case 2: return (int)v; default: return (i64)v; } }
static u64 model(int op,u64 old,u64 v,int lg){ const u64 m=mask_of(lg); switch(op){ case 0: return (old+v)&m; case 1: return old&~v; case 2: return old^v; case 3: return old|v;
    case 4: return sext(old,lg)>sext(v,lg)?old:v; case 5: return sext(old,lg)<sext(v,lg)?old:v; case 6: return old>v?old:v; case 7: return old<v?old:v; default: return v; } }
static const u64 AROUND=0x5a5aa5a5c3c33c3cul;
static void rmw_test(){ for(int op=0;op<9;op++)for(int k=0;k<16;k++){ const int lg=k&3; const u64 m=mask_of(lg);
    for(u64 a:vals)for(u64 b:vals){ alignas(16) u64 mem[2]={(AROUND&~m)|(a&m),AROUND}; const u64 o=rmw[op][k](mem,b),n=model(op,a&m,b&m,lg);
      is(o==(a&m)&&mem[0]==((AROUND&~m)|n)&&mem[1]==AROUND,"%s form %d: memory %lx, operand %lx: old %lx, now %lx",opname[op],k,a,b,o,mem[0]); } } }

#define CW(ins) [](void*p,u64 e,u64 d)->u64{ asm volatile(".arch_extension lse\n" ins " %w0,%w1,[%2]":"+r"(e):"r"(d),"r"(p):"memory"); return e; }
#define CX(ins) [](void*p,u64 e,u64 d)->u64{ asm volatile(".arch_extension lse\n" ins " %x0,%x1,[%2]":"+r"(e):"r"(d),"r"(p):"memory"); return e; }
#define CORDER(o) CW("cas" o "b"),CW("cas" o "h"),CW("cas" o),CX("cas" o)
static u64 (*const cases[16])(void*,u64,u64)={ CORDER(""),CORDER("a"),CORDER("l"),CORDER("al") };
static void cas_test(){ for(int k=0;k<16;k++){ const int lg=k&3; const u64 m=mask_of(lg);
    for(u64 a:vals)for(u64 b:vals)for(int equal=0;equal<2;equal++){ alignas(16) u64 mem[2]={(AROUND&~m)|(a&m),AROUND}; const u64 e=equal?a:a^(b|1),d=b*0x9e3779b97f4a7c15ul;
      // the bits above the size do not count in what is compared
      const bool hit=(e&m)==(a&m); const u64 o=cases[k](mem,e,d);
      is(o==(a&m)&&mem[0]==((AROUND&~m)|((hit?d:a)&m))&&mem[1]==AROUND,"cas form %d: memory %lx, expected %lx, new %lx: old %lx, now %lx",k,a,e,d,o,mem[0]); } } }

#define PAIR(ins,w) [](void*p,u64*e,const u64*d){ register u64 e0 asm("x2")=e[0],e1 asm("x3")=e[1],d0 asm("x4")=d[0],d1 asm("x5")=d[1]; \
  asm volatile(".arch_extension lse\n" ins " " w "2," w "3," w "4," w "5,[%4]":"+r"(e0),"+r"(e1):"r"(d0),"r"(d1),"r"(p):"memory"); e[0]=e0; e[1]=e1; }
static void (*const pairs[8])(void*,u64*,const u64*)={ PAIR("casp","w"),PAIR("caspa","w"),PAIR("caspl","w"),PAIR("caspal","w"),PAIR("casp","x"),PAIR("caspa","x"),PAIR("caspl","x"),PAIR("caspal","x") };
static void casp_test(){ for(int k=0;k<8;k++)for(int miss=0;miss<3;miss++){ const bool wide=k>=4; alignas(16) u64 mem[4];
    u64 was[2]={0x1111111122222222ul,0x3333333344444444ul}; const u64 d[2]={0x5555555566666666ul,0x7777777788888888ul}; u64 e[2]={was[0],was[1]}; if(miss)e[miss-1]^=1;
    if(wide){ mem[0]=was[0]; mem[1]=was[1]; } else { mem[0]=(was[0]&0xffffffff)|(was[1]<<32); mem[1]=AROUND; } mem[2]=AROUND; pairs[k](mem,e,d);
    const u64 m=wide?~0ul:0xfffffffful; const u64 now0=wide?mem[0]:mem[0]&m,now1=wide?mem[1]:mem[0]>>32;
    is(e[0]==(was[0]&m)&&e[1]==(was[1]&m)&&now0==((miss?was[0]:d[0])&m)&&now1==((miss?was[1]:d[1])&m)&&mem[2]==AROUND&&(wide||mem[1]==AROUND),"casp form %d, miss %d: old %lx %lx, now %lx %lx",k,miss,e[0],e[1],now0,now1); } }

static void registers_test(){ alignas(16) u64 m[2]; u64 o,p;
  m[0]=5; asm volatile(".arch_extension lse\n stadd %x0,[%1]"::"r"(3ul),"r"(m):"memory"); is(m[0]==8,"stadd");
  m[0]=5; asm volatile(".arch_extension lse\n ldaddal xzr,%x0,[%1]":"=r"(o):"r"(m):"memory"); is(o==5&&m[0]==5,"ldaddal of xzr");
  m[0]=0; asm volatile(".arch_extension lse\n casal xzr,%x0,[%1]"::"r"(9ul),"r"(m):"memory"); is(m[0]==9,"casal that expects xzr");
  m[0]=9; o=9; asm volatile(".arch_extension lse\n cas %x0,xzr,[%1]":"+r"(o):"r"(m):"memory"); is(o==9&&m[0]==0,"cas that stores xzr");
  m[0]=10; o=4; asm volatile(".arch_extension lse\n ldadd %x0,%x0,[%1]":"+r"(o):"r"(m):"memory"); is(o==10&&m[0]==14,"ldadd into its own operand");
  m[0]=77; p=(u64)m; asm volatile(".arch_extension lse\n swp %x1,%x0,[%0]":"+r"(p):"r"(1ul):"memory"); is(p==77&&m[0]==1,"swp into its own address");
  asm volatile(".arch_extension lse\n sub sp,sp,#16\n str %x1,[sp]\n ldadd %x1,%x0,[sp]\n ldr %x2,[sp]\n add sp,sp,#16":"=&r"(o),"+r"(m[1]),"=&r"(p)::"memory"); is(o==m[1]&&p==2*m[1],"ldadd at sp");
  for(u64 f=0;f<16;f++){ u64 now; m[0]=1; asm volatile(".arch_extension lse\n msr nzcv,%x1\n ldaddal %x2,%x0,[%3]\n mov %x0,#1\n casal %x0,%x2,[%3]\n mrs %x0,nzcv":"=&r"(now):"r"(f<<28),"r"(2ul),"r"(m):"memory","cc"); is(now==f<<28,"flags %lx became %lx",f<<28,now); } }

// ---- several threads on the same words ----
enum{ THREADS=4,ROUNDS=5000 };
static u64 added,swapped,guarded; static u32 word_lock; alignas(16) static u64 both[2];
static void*work(void*){ for(int i=0;i<ROUNDS;i++){ rmw[0][15](&added,1); for(u64 o=swapped;;){ const u64 s=cases[15](&swapped,o,o+1); if(s==o)break; o=s; }
    u64 e[2]={__atomic_load_n(&both[0],__ATOMIC_RELAXED),__atomic_load_n(&both[1],__ATOMIC_RELAXED)}; for(;;){ const u64 w[2]={e[0],e[1]},d[2]={e[0]+1,e[1]+3}; pairs[7](both,e,d); if(e[0]==w[0]&&e[1]==w[1])break; }
    while(rmw[8][4*3+2](&word_lock,1)){} guarded++; __atomic_store_n(&word_lock,0,__ATOMIC_RELEASE); } return 0; }
static void threads_test(){ pthread_t t[THREADS]; for(auto&x:t)pthread_create(&x,0,work,0); for(auto&x:t)pthread_join(x,0); const u64 n=(u64)THREADS*ROUNDS;
  is(added==n,"ldadd from threads: %lu of %lu",added,n); is(swapped==n,"cas from threads: %lu",swapped); is(both[0]==n&&both[1]==3*n,"casp from threads: %lu %lu",both[0],both[1]); is(guarded==n,"lock of swp from threads: %lu",guarded); }

// ---- pointer authentication ----
asm(".text\n.arch armv8.3-a\n"
    "f_retaa: paciasp\n mov x0,#41\n add x0,x0,#1\n retaa\n"
    "f_retab: pacibsp\n mov x0,#43\n retab\n"
    ".global f_twice\nf_twice: add x0,x0,x0\n ret\n"   // global: a local label's address, read through the GOT, loses its offset
#define CALL(name,sign,branch) name ": stp x29,x30,[sp,#-16]!\n mov x9,x0\n mov x10,#7\n mov x0,x1\n " sign "\n " branch "\n ldp x29,x30,[sp],#16\n ret\n"
    CALL("c_blraa","pacia x9,x10","blraa x9,x10") CALL("c_blrab","pacib x9,x10","blrab x9,x10") CALL("c_blraaz","paciza x9","blraaz x9") CALL("c_blrabz","pacizb x9","blrabz x9")
    CALL("c_lr","mov x30,x9\n paciza x30","blraaz x30")
#define JUMP(name,sign,branch) name ": mov x9,x0\n mov x10,#7\n mov x0,x1\n " sign "\n " branch "\n"
    JUMP("c_braa","pacia x9,x10","braa x9,x10") JUMP("c_brab","pacib x9,x10","brab x9,x10") JUMP("c_braaz","paciza x9","braaz x9") JUMP("c_brabz","pacizb x9","brabz x9")
    ".arch armv8-a\n");
extern "C" { long f_retaa(),f_retab(),c_blraa(void*,long),c_blrab(void*,long),c_blraaz(void*,long),c_blrabz(void*,long),c_lr(void*,long),c_braa(void*,long),c_brab(void*,long),c_braaz(void*,long),c_brabz(void*,long); void f_twice(); }
#define PAC(code) ".arch armv8.3-a\n " code "\n .arch armv8-a"
static void pac_test(){ is(f_retaa()==42,"retaa"); is(f_retab()==43,"retab");
  long (*const c[])(void*,long)={c_blraa,c_blrab,c_blraaz,c_blrabz,c_lr,c_braa,c_brab,c_braaz,c_brabz}; for(int i=0;i<9;i++)is(c[i]((void*)f_twice,21)==42,"branch %d",i);
  static u64 data[4]={100,101,102,103}; const u64 x=(u64)&data[1],mod=0x1234; u64 p=x,q,v;
  asm volatile(PAC("pacia %x0,%x1\n autia %x0,%x1\n pacib %x0,%x1\n autib %x0,%x1"):"+r"(p):"r"(mod)); is(p==x,"pac and aut by register");
  p=x; asm volatile(PAC("paciza %x0\n autiza %x0\n pacdzb %x0\n autdzb %x0"):"+r"(p)); is(p==x,"pac and aut of zero");
  p=x; asm volatile(PAC("pacia %x0,%x1\n xpaci %x0\n pacda %x0,%x1\n xpacd %x0"):"+r"(p):"r"(mod)); is(p==x,"xpac");
  asm volatile(PAC("mov %x0,%x2\n pacdza %x0\n ldraa %x1,[%x0]"):"=&r"(q),"=&r"(v):"r"(x)); is(v==101,"ldraa: %lu",v);
  asm volatile(PAC("mov %x0,%x2\n pacdza %x0\n ldraa %x1,[%x0,#16]"):"=&r"(q),"=&r"(v):"r"(x)); is(v==103,"ldraa with an offset: %lu",v);
  asm volatile(PAC("mov %x0,%x2\n pacdzb %x0\n ldrab %x1,[%x0,#-8]"):"=&r"(q),"=&r"(v):"r"(x)); is(v==100,"ldrab below: %lu",v);
  asm volatile(PAC("mov %x0,%x2\n pacdza %x0\n ldraa %x1,[%x0,#8]!"):"=&r"(q),"=&r"(v):"r"(x)); is(v==102&&q==x+8,"ldraa that moves its base: %lu %lx",v,q);
  u64 g[3]; const u64 in[3][2]={{1,2},{1,2},{1,3}}; for(int i=0;i<3;i++)asm volatile(PAC("pacga %x0,%x1,%x2"):"=r"(g[i]):"r"(in[i][0]),"r"(in[i][1])); is(g[0]==g[1]&&g[0]!=g[2]&&!(g[0]&0xffffffff),"pacga: %lx %lx %lx",g[0],g[1],g[2]); }

// ---- the guest's own SIGILL ----
struct Act{ void*h; u64 flags; void*rest; u64 mask; };   // the kernel's
static bool linked;   // ill.cc is in this program; else the runtime under it takes sigaction
static void act(const Act*a,Act*old){ const long r=linked?ill_sigaction((u64)a,(u64)old,8,true):syscall(SYS_rt_sigaction,SIGILL,a,old,8); is(!r,"sigaction: %ld",r); }
static volatile int hits,code; static volatile u64 at,here; static volatile bool usr1_blocked; static sigjmp_buf back;
static void on(int,siginfo_t*i,void*c){ ucontext_t*u=(ucontext_t*)c; hits++; code=i->si_code; int x=0; here=(u64)&x; sigset_t s; sigprocmask(SIG_BLOCK,0,&s); usr1_blocked=sigismember(&s,SIGUSR1);
  u64 one=1; rmw[0][15](&one,1);   // a handler may use the same instructions
  is(one==2,"ldadd in the handler");
  if(i->si_code>0){ at=u->uc_mcontext.pc; is(at==(u64)i->si_addr,"address of the instruction"); u->uc_mcontext.pc+=4; } }
static void leave(int,siginfo_t*,void*){ siglongjmp(back,1); }
#define UDF() asm volatile("udf #0"::: "memory")
static void signals_test(){ Act was,now,a={(void*)on,SA_SIGINFO,0,0}; act(&a,&was); act(0,&now); is(now.h==a.h&&now.flags==a.flags,"what was set is told again");
  hits=0; UDF(); is(hits==1&&code>0,"an unknown instruction reaches the guest's handler: %d %d",hits,code);
  static char alt[65536]; stack_t st={alt,0,sizeof alt}; sigaltstack(&st,0); UDF(); is(here<(u64)alt||here>=(u64)alt+sizeof alt,"not on the other stack unless asked");
  a.flags=SA_SIGINFO|SA_ONSTACK; a.mask=(1ul<<(SIGUSR1-1))|(1ul<<(SIGILL-1)); act(&a,0); UDF(); is(here>=(u64)alt&&here<(u64)alt+sizeof alt,"on the other stack"); is(usr1_blocked,"its mask holds while it runs");
  sigset_t s; sigprocmask(SIG_BLOCK,0,&s); is(!sigismember(&s,SIGUSR1),"and not after");
  hits=0; raise(SIGILL); is(hits==1&&code<=0,"a signal sent by a program");
  a.h=(void*)SIG_IGN; a.mask=0; act(&a,0); hits=0; raise(SIGILL); is(hits==0,"ignored");
  a.h=(void*)on; a.flags=SA_SIGINFO|SA_RESETHAND; act(&a,0); UDF(); act(0,&now); is(!now.h,"back to default after one");
  a.h=(void*)leave; a.flags=SA_SIGINFO; act(&a,0); if(!sigsetjmp(back,1)){ UDF(); is(false,"siglongjmp out of the handler"); } else is(true,"");
  a.h=(void*)on; act(&a,0); for(int dfl=0;dfl<2;dfl++){ pid_t c=fork(); if(!c){ if(dfl){ Act d={0,0,0,0}; act(&d,0); UDF(); _exit(0); } hits=0; UDF(); _exit(hits==1?7:1); } int w=0; waitpid(c,&w,0);
    is(dfl?WIFSIGNALED(w)&&WTERMSIG(w)==SIGILL:WIFEXITED(w)&&WEXITSTATUS(w)==7,dfl?"without a handler the program ends by SIGILL: %x":"a forked child has the handler: %x",w); }
  if(linked){ Act other={0,0,0,0}; ill_sigaction((u64)&other,0,8,false); act(0,&now); is(now.h==a.h,"a child that shares its parent's memory changes nothing"); }
  act(&was,0); }

int main(int argc,char**argv){ setvbuf(stdout,0,_IONBF,0); const bool guest=argc>1&&!strcmp(argv[1],"guest"); const bool signals=guest&&argc>2&&!strcmp(argv[2],"signals"); linked=!guest;
  if(linked){ ill_setup(getauxval(AT_HWCAP)); is(!ill_miss==((getauxval(AT_HWCAP)&0xc0000100ul)==0xc0000100ul),"takes SIGILL only where something is missing"); }
  rmw_test(); cas_test(); casp_test(); registers_test(); threads_test(); pac_test();
  if(signals||(linked&&ill_miss))signals_test();
  if(linked&&ill_miss)is(strstr(said,"ill LSE done")&&strstr(said,"ill PAC done")&&strstr(said,"ill unknown NOT DONE insn=0"),"the log names them:\n%s",said);
  printf("%ld checks, %d wrong%s%s\n",tried,bad,linked?(ill_miss?" (emulated)":" (the processor's own)"):" (under the runtime)",bad?"":": ill ok"); return bad!=0; }
