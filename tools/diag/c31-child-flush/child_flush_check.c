/* The planning child must flush its own stdio before _exit, or anything it printed is
   discarded. Exercises the real trusted ABI (mochid_plan_child); no replacement extern.

   Without the flush this test FAILS: the child's line is written into a block-buffered
   stdout -- which is what stdout is whenever output is redirected to a file, as it is
   under systemd -- and _exit throws the buffer away. That is why child-side phase logging
   produced nothing on Linux (MEM's child_plan_phases.sh). */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

void lean_initialize_runtime_module(void);
extern lean_obj_res mochid_plan_child(lean_obj_arg, uint64_t, uint32_t, lean_obj_arg);

/* The child's body: print through BUFFERED stdio, then return a small result. The print
   is deliberately not followed by a flush here -- the flush under test is the shim's. */
static lean_obj_res payload(lean_obj_arg unit) {
  lean_dec(unit);
  printf("child-flush-probe: the child printed this\n");
  lean_object *out = lean_alloc_sarray(1, 4, 4);
  memcpy(lean_sarray_cptr(out), "okay", 4);
  return out;
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: child_flush_check OUTFILE\n"); return 2; }
  /* Redirect stdout to a FILE, which makes it block-buffered -- the condition under
     which the bug appears. A terminal would be line-buffered and would hide it. */
  if (!freopen(argv[1], "w", stdout)) { fprintf(stderr, "cannot redirect stdout\n"); return 2; }
  lean_initialize_runtime_module();
  lean_io_mark_end_initialization();
  lean_object *f = lean_alloc_closure((void *)payload, 1, 0);
  lean_object *io = mochid_plan_child(f, 128 * 1024 * 1024ULL, 30000, lean_box(0));
  if (lean_io_result_is_error(io)) return 3;
  lean_object *pair = lean_io_result_get_value(io);
  unsigned status = lean_unbox(lean_ctor_get(pair, 0));
  lean_object *bytes = lean_ctor_get(pair, 1);
  int good = status == 0 && lean_sarray_size(bytes) == 4
             && memcmp(lean_sarray_cptr(bytes), "okay", 4) == 0;
  lean_dec(io);
  fflush(stdout);
  /* The parent's own verdict goes to stderr, so it cannot be confused with the child's
     line in the redirected file. */
  fprintf(stderr, "status=%u result_ok=%d\n", status, good);
  return good ? 0 : 1;
}
