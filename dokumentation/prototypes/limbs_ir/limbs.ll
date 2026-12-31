; The two innermost loops of integer once, in LLVM IR, for every processor (PLAN.md, "Idea for other processors"). To compare on this machine:
;   llc -O3 -filetype=obj limbs.ll -o limbs.o && clang++ -std=c++20 -O2 -I../../../edoxac/runtime bench.cc limbs.o -o bench && ./bench
; r[0..4k) += x[0..4k) * y, returns the carry: the innermost loop of a product, four limbs of 64 bits at a time
define i64 @addmul(ptr %r, ptr %x, i64 %k, i64 %y) nounwind {
entry:
  %yw = zext i64 %y to i320
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%i1, %loop]
  %c = phi i64 [0, %entry], [%c1, %loop]
  %xp = getelementptr i256, ptr %x, i64 %i
  %rp = getelementptr i256, ptr %r, i64 %i
  %xv = load i256, ptr %xp, align 8
  %rv = load i256, ptr %rp, align 8
  %xw = zext i256 %xv to i320
  %rw = zext i256 %rv to i320
  %cw = zext i64 %c to i320
  %p = mul nuw i320 %xw, %yw
  %s = add nuw i320 %p, %rw
  %t = add nuw i320 %s, %cw
  %lo = trunc i320 %t to i256
  %h = lshr i320 %t, 256
  %c1 = trunc i320 %h to i64
  store i256 %lo, ptr %rp, align 8
  %i1 = add i64 %i, 1
  %e = icmp eq i64 %i1, %k
  br i1 %e, label %out, label %loop
out:
  ret i64 %c1
}
; r = x + y, 4k limbs
define i64 @addn(ptr %r, ptr %x, ptr %y, i64 %k) nounwind {
entry:
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%i1, %loop]
  %c = phi i64 [0, %entry], [%c1, %loop]
  %xp = getelementptr i256, ptr %x, i64 %i
  %yp = getelementptr i256, ptr %y, i64 %i
  %rp = getelementptr i256, ptr %r, i64 %i
  %xv = load i256, ptr %xp, align 8
  %yv = load i256, ptr %yp, align 8
  %xw = zext i256 %xv to i320
  %yw = zext i256 %yv to i320
  %cw = zext i64 %c to i320
  %s = add nuw i320 %xw, %yw
  %t = add nuw i320 %s, %cw
  %lo = trunc i320 %t to i256
  %h = lshr i320 %t, 256
  %c1 = trunc i320 %h to i64
  store i256 %lo, ptr %rp, align 8
  %i1 = add i64 %i, 1
  %e = icmp eq i64 %i1, %k
  br i1 %e, label %out, label %loop
out:
  ret i64 %c1
}
