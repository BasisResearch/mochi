/* Exercise the existing trusted child ABI; no replacement extern or service. */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

/* Existing runtime initialization entry, as declared by Lean generated mains. */
void lean_initialize_runtime_module(void);
extern lean_obj_res mochid_plan_child(lean_obj_arg, uint64_t, uint32_t, lean_obj_arg);
static size_t output_size;
static unsigned hold_ms;
static size_t child_allocation;
static int child_crash;
static uint64_t ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC,&ts);
  return (uint64_t)ts.tv_sec*1000000000ULL+ts.tv_nsec;
}
static lean_obj_res payload(lean_obj_arg unit) {
  lean_dec(unit);
  if (child_crash) _exit(7);
  volatile unsigned char *held=child_allocation?malloc(child_allocation):NULL;
  if (child_allocation && !held) _exit(9);
  if (held) for (size_t i=0;i<child_allocation;i+=4096) held[i]=0x5a;
  if (hold_ms) usleep((useconds_t)hold_ms*1000);
  lean_object *out=lean_alloc_sarray(1,output_size,output_size);
  for (size_t i=0;i<output_size;i++) lean_sarray_cptr(out)[i]=(unsigned char)(i*73+19);
  free((void*)held);
  return out;
}
int main(int argc,char **argv) {
  if (argc!=6) return 2;
  size_t parent_size=strtoull(argv[1],0,10);
  output_size=strtoull(argv[2],0,10);
  child_allocation=strtoull(argv[3],0,10);
  hold_ms=(unsigned)strtoul(argv[4],0,10);
  int expected=atoi(argv[5]);
  child_crash=expected==2;
  lean_initialize_runtime_module();
  lean_io_mark_end_initialization();
  unsigned char *parent=parent_size?malloc(parent_size):NULL;
  if (parent) memset(parent,0x33,parent_size);
  uint64_t cap=expected==5?4*1024*1024ULL:128*1024*1024ULL;
  uint32_t timeout=expected==1?20:30000;
  lean_object *f=lean_alloc_closure((void*)payload,1,0);
  uint64_t begin=ns();
  lean_object *io=mochid_plan_child(f,cap,timeout,lean_box(0));
  if (lean_io_result_is_error(io)) return 3;
  lean_object *pair=lean_io_result_get_value(io);
  unsigned status=lean_unbox(lean_ctor_get(pair,0));
  lean_object *bytes=lean_ctor_get(pair,1);
  int good=status==(unsigned)expected;
  if (status==0) {
    good=good&&lean_sarray_size(bytes)==output_size;
    for (size_t i=0;i<lean_sarray_size(bytes);i++)
      if (lean_sarray_cptr(bytes)[i]!=(unsigned char)(i*73+19)) { good=0;break; }
  } else good=good&&lean_sarray_size(bytes)==0;
  printf("status=%u bytes=%zu ms=%.3f mismatches=%d\n",status,lean_sarray_size(bytes),
         (ns()-begin)/1000000.0,good?0:1);
  if (parent_size&&parent[parent_size/2]!=0x33) good=0;
  lean_dec(io);free(parent);
  return good?0:1;
}
