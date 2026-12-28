import subprocess,statistics as st
def run(b,op,n,k):
    out=[subprocess.run(['./'+b,str(op),str(n)],capture_output=True,text=True,timeout=60).stdout.split() for _ in range(k)]
    return st.median(float(o[0]) for o in out),out[0][1]
names=['logistic','sqrt 2','exp 1','log 2','sin 1','arctan 1/3','pi']
jobs=[(0,n) for n in (60,1000,3000,10000)]+[(o,d) for d in (50,1000,10000) for o in range(1,7)]
R=[]
for o,n in jobs:
    r=[names[o],n]
    for b in ('ed','irram','arb'):
        t,a=run(b,o,n,5); r+=[t,a]
    R.append(r); print(f"{r[0]:11}{n:6} "+' '.join(f"{r[i]:10.3f}" for i in (2,4,6))+'  '+' '.join(x[:14] for x in r[3::2]),flush=True)
