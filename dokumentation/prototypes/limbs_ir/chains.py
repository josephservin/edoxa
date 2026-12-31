# The innermost loops of integer in LLVM IR again, with the carries as chains of llvm.uadd.with.overflow.i64, in blocks of 4, 8 and 16 limbs:
#   add4, add8, add16   r = x + y          mul4, mul8, mul16   r += x * y: a row of lower halves, then one of upper halves with the limb carried in
# To compare on this machine:
#   python3 chains.py > chains.ll && llc -O3 -filetype=obj chains.ll -o chains.o && llc -O3 -filetype=obj limbs.ll -o limbs.o
#   clang++ -std=c++20 -O2 -I../../../edoxac/runtime chains.cc chains.o limbs.o -o chains && ./chains
print("declare {i64,i1} @llvm.uadd.with.overflow.i64(i64,i64)")
def adc(n,a,b,c):
  print(f"  %{n}p = call {{i64,i1}} @llvm.uadd.with.overflow.i64(i64 {a}, i64 {b})\n  %{n}s = extractvalue {{i64,i1}} %{n}p, 0\n  %{n}d = extractvalue {{i64,i1}} %{n}p, 1")
  if c is None: print(f"  %{n}t = add i64 %{n}s, 0\n  %{n}c = or i1 %{n}d, false"); return
  print(f"  %{n}z = zext i1 {c} to i64\n  %{n}q = call {{i64,i1}} @llvm.uadd.with.overflow.i64(i64 %{n}s, i64 %{n}z)\n  %{n}t = extractvalue {{i64,i1}} %{n}q, 0\n  %{n}e = extractvalue {{i64,i1}} %{n}q, 1\n  %{n}c = or i1 %{n}d, %{n}e")
for W in (4,8,16):
  print(f"define i64 @mul{W}(ptr %r, ptr %x, i64 %k, i64 %y) nounwind {{\nentry:\n  %yw = zext i64 %y to i128\n  br label %loop\nloop:\n  %i = phi i64 [0, %entry], [%i1, %loop]\n  %c = phi i64 [0, %entry], [%cn, %loop]\n  %b = mul i64 %i, {W}")
  for j in range(W): print(f"  %o{j} = add i64 %b, {j}\n  %xp{j} = getelementptr i64, ptr %x, i64 %o{j}\n  %rp{j} = getelementptr i64, ptr %r, i64 %o{j}\n  %x{j} = load i64, ptr %xp{j}\n  %r{j} = load i64, ptr %rp{j}\n  %w{j} = zext i64 %x{j} to i128\n  %m{j} = mul nuw i128 %w{j}, %yw\n  %l{j} = trunc i128 %m{j} to i64\n  %hh{j} = lshr i128 %m{j}, 64\n  %h{j} = trunc i128 %hh{j} to i64")
  for j in range(W): adc(f"a{j}",f"%r{j}",f"%l{j}",f"%a{j-1}c" if j else None)
  print(f"  %az = zext i1 %a{W-1}c to i64\n  %hl = add i64 %h{W-1}, %az")
  for j in range(W): adc(f"b{j}",f"%a{j}t",f"%h{j-1}" if j else "%c",f"%b{j-1}c" if j else None)
  print(f"  %bz = zext i1 %b{W-1}c to i64\n  %cn = add i64 %hl, %bz")
  for j in range(W): print(f"  store i64 %b{j}t, ptr %rp{j}")
  print("  %i1 = add i64 %i, 1\n  %e = icmp eq i64 %i1, %k\n  br i1 %e, label %out, label %loop\nout:\n  ret i64 %cn\n}")
for W in (4,8,16):
  print(f"define i64 @add{W}(ptr %r, ptr %x, ptr %y, i64 %k) nounwind {{\nentry:\n  br label %loop\nloop:\n  %i = phi i64 [0, %entry], [%i1, %loop]\n  %c0 = phi i1 [0, %entry], [%c{W}, %loop]\n  %b = mul i64 %i, {W}")
  for j in range(W): print(f"  %o{j} = add i64 %b, {j}\n  %xp{j} = getelementptr i64, ptr %x, i64 %o{j}\n  %yp{j} = getelementptr i64, ptr %y, i64 %o{j}\n  %rp{j} = getelementptr i64, ptr %r, i64 %o{j}\n  %xv{j} = load i64, ptr %xp{j}\n  %yv{j} = load i64, ptr %yp{j}")
  for j in range(W): print(f"  %p{j} = call {{i64,i1}} @llvm.uadd.with.overflow.i64(i64 %xv{j}, i64 %yv{j})\n  %s{j} = extractvalue {{i64,i1}} %p{j}, 0\n  %d{j} = extractvalue {{i64,i1}} %p{j}, 1\n  %z{j} = zext i1 %c{j} to i64\n  %q{j} = call {{i64,i1}} @llvm.uadd.with.overflow.i64(i64 %s{j}, i64 %z{j})\n  %t{j} = extractvalue {{i64,i1}} %q{j}, 0\n  %e{j} = extractvalue {{i64,i1}} %q{j}, 1\n  %c{j+1} = or i1 %d{j}, %e{j}")
  for j in range(W): print(f"  store i64 %t{j}, ptr %rp{j}")
  print(f"  %i1 = add i64 %i, 1\n  %e = icmp eq i64 %i1, %k\n  br i1 %e, label %out, label %loop\nout:\n  %h = zext i1 %c{W} to i64\n  ret i64 %h\n}}")
