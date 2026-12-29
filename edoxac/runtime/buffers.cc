// Buffers (lib/buffers.edoxa): a handle with the number of words in i and the words, in a
// block of the heap that holds no pointers, in cname. at and put are compiled in place
// (codegen.cc, arithmetic); the functions here serve programs built with -g.
#include "rt.h"

#include <algorithm>
#include <cstddef>
#include <cstring>

#define EDOXA_FN extern "C" int32_t

// Compiled code reads these fields (codegen.cc, buffer)
static_assert(offsetof(edoxaTerm, i) == 16 && offsetof(edoxaTerm, cname) == 24);

static edoxaTerm *bufferArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_HANDLE || t->ctor() != HD_BUFFER) {
    edoxa_fatal("instantiation error: a buffer is needed");
  }
  return t;
}
static int64_t *words(edoxaTerm *b) { return (int64_t *)const_cast<char *>(b->cname); }

int64_t *bufferWords(edoxaTerm *t, int64_t &n) {
  t = bufferArg(t);
  n = t->i;
  return words(t);
}

extern "C" [[noreturn]] void edoxa_buf_outside(int64_t i, int64_t n) {
  edoxa_fatal("the buffer has " + std::to_string(n) + " places, from 0 on, but not the place " + std::to_string(i));
}
static int64_t &place(edoxaTerm *at, edoxaTerm *b) {
  int64_t i = edoxa_int_value(at);
  b = bufferArg(b);
  if ((uint64_t)i >= (uint64_t)b->i) {
    edoxa_buf_outside(i, b->i);
  }
  return words(b)[i];
}

EDOXA_FN edoxa_buf_with(edoxaTerm **) { edoxa_fatal("with_buffer: called without its goal"); }
extern "C" edoxaTerm *edoxa_buf_make(int64_t n) {
  if (n < 0 || n > (int64_t)1 << 40) {
    edoxa_fatal("with_buffer: impossible size " + std::to_string(n));
  }
  size_t size = (size_t)std::max<int64_t>(n, 1) * sizeof(int64_t);
  void *p = heapAlloc(H_DATA, size);
  memset(p, 0, size);
  return newHandle(HD_BUFFER, n, p);
}
EDOXA_FN edoxa_buf_new(edoxaTerm **a) { return edoxa_unify(a[1], edoxa_buf_make(edoxa_int_value(a[0]))); }
EDOXA_FN edoxa_buf_at(edoxaTerm **a) { return edoxa_unify(a[2], edoxa_int(place(a[0], a[1]))); }
EDOXA_FN edoxa_buf_put(edoxaTerm **a) {
  place(a[0], a[2]) = edoxa_int_value(a[1]);
  return 1;
}
EDOXA_FN edoxa_buf_size(edoxaTerm **a) { return edoxa_unify(a[1], edoxa_int(bufferArg(a[0])->i)); }
EDOXA_FN edoxa_buf_to_array(edoxaTerm **a) {
  edoxaTerm *b = bufferArg(a[0]);
  edoxaVec xs;
  for (int64_t i = 0; i < b->i; ++i) {
    xs.push_back(edoxa_int(words(b)[i]));
  }
  return edoxa_unify(a[1], arrayOfItems(std::move(xs)));
}
EDOXA_FN edoxa_buf_load(edoxaTerm **a) {
  edoxaVec xs;
  arrayItems(deref(a[0]), xs);
  int64_t from = edoxa_int_value(a[1]);
  edoxaTerm *b = bufferArg(a[2]);
  if (from < 0 || from > b->i || (int64_t)xs.size() > b->i - from) {
    edoxa_fatal("array_to_buffer: " + std::to_string(xs.size()) + " elements from the place " + std::to_string(from) +
                " on do not fit a buffer of " + std::to_string(b->i));
  }
  for (size_t k = 0; k < xs.size(); ++k) {
    words(b)[from + (int64_t)k] = edoxa_int_value(xs[k]);
  }
  return 1;
}
