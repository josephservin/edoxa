/* All that tests/rust/only.edoxa needs of a runtime: its rules take numbers and make no term,
 * so that the trail stays empty. */
#include <stdint.h>
void edoxa_ctors(const char *const *names, const int32_t *indexes, int32_t n) { (void)names, (void)indexes, (void)n; }
uint64_t edoxa_mark(void) { return 0; }
void edoxa_undo(uint64_t mark) { (void)mark; }
/* The core of a computer with an operating system was compiled for unwinding, which this
 * program does not do. That of a target without one does not ask for it. */
void rust_eh_personality(void) {}
