# The tables of quick256.h, from whole numbers
W=400
def e(num,den):
    one=1<<W; t=s=one; n=1
    while t:
        t=t*num//(den*n); s+=t; n+=1
    return s
def ln2():
    s=0;k=0
    while True:
        t=(1<<W)//((2*k+1)*3**(2*k+1))
        if not t: return 2*s
        s+=t;k+=1
def row(v,n): return "{"+", ".join("0x%016x"%(v>>64*i&(1<<64)-1) for i in range(n))+"}"
def table(name,vs,n,c):
    print("// "+c); print("inline constexpr uint64_t %s[%d][%d] = {\n    "%(name,len(vs),n)+",\n    ".join(row(v,n) for v in vs)+"};")
print("#pragma once\n// Made by gen256.py. The lowest limb first\n#include <cstdint>\nnamespace quick256 {")
table("E32",[e(i,32)>>W-255 for i in range(23)],4,"e^(i/32) * 2^255")
table("E1024",[e(i,1024)>>W-255 for i in range(32)],4,"e^(i/1024) * 2^255")
table("E32768",[e(i,32768)>>W-255 for i in range(32)],4,"e^(i/32768) * 2^255")
f=1;inv=[]
for q in range(2,15):
    f*=q; inv.append((1<<256)//f)
table("Inverse",inv,4,"2^256 / (q + 2)!")
print("// log 2 * 2^320\ninline constexpr uint64_t Log2[5] = "+row(ln2()>>W-320,5)+";\n}")
