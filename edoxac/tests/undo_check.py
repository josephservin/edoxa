# undo_check.py FILE.ll...: does code that edc wrote use a cell after edoxa_undo(M) that it made after M = edoxa_mark()?
# The runtime of Apodikt gives these cells back (edoxart.rs, RECLAIM), so there must be none
import re,sys
def funcs(t):
    cur=None
    for l in t.split('\n'):
        if l.startswith('define'): cur=(l,[])
        elif l=='}' and cur: yield cur; cur=None
        elif cur: cur[1].append(l)
V=re.compile(r'%("[^"]*"|[\w.\-$]+)')
tot=bad=0
for f in sys.argv[1:]:
    for h,ls in funcs(open(f).read()):
        if not any('@edoxa_undo' in l for l in ls): continue
        ins=[];lab={};
        for l in ls:
            m=re.match(r'("?[\w.\-$]+"?):',l)
            if m: lab[m[1].strip('"')]=len(ins)
            elif l.strip(): ins.append(l.strip())
        n=len(ins); succ=[[] for _ in ins]; ph=[]; de=[None]*n; us=[set() for _ in ins]
        for i,l in enumerate(ins):
            m=re.match(r'%("[^"]*"|[\w.\-$]+) = ',l); body=l; raw=l
            if m: de[i]=m[1]; body=l[m.end():]
            if re.match(r'(br|switch) ',l): succ[i]=[lab[x.strip('"')] for x in re.findall(r'label %("[^"]*"|[\w.\-$]+)',l)]; body=re.sub(r'label %("[^"]*"|[\w.\-$]+)','',body)
            elif re.match(r'(ret|unreachable)',l): pass
            elif i+1<n: succ[i]=[i+1]
            if body.startswith('phi') and i+1<n: succ[i]=[i+1]
            if re.match(r'phi ',body):
                ph.append((i,re.findall(r'\[ ([^,]+), %("[^"]*"|[\w.\-$]+)',raw))); continue
            us[i]={x.group(1) for x in V.finditer(body)}
        starts=sorted(lab.values())
        def last(name):
            i=lab[name.strip('"')] if name.strip('"') in lab else 0
            while succ[i]==[i+1] and not re.match(r'(br|switch) ',ins[i]): i+=1
            return i
        for i,ops in ph:
            for v,l in ops:
                for x in V.finditer(v): us[last(l)].add(x.group(1))
        live=[set() for _ in ins]; ch=True
        while ch:
            ch=False
            for i in range(n-1,-1,-1):
                out=set().union(*[live[s] for s in succ[i]]) if succ[i] else set()
                new=(out-{de[i]})|us[i]
                if new!=live[i]: live[i]=new; ch=True
        for i,l in enumerate(ins):
            m=re.search(r'@edoxa_undo\(i64 %("[^"]*"|[\w.\-$]+)\)',l)
            if 'edoxa_undo' in l and not m and 'call' in l: print('odd',f,l); continue
            if not m: continue
            tot+=1
            M=[j for j in range(n) if de[j]==m[1]]
            if not M or 'edoxa_mark' not in ins[M[0]]: print('mark?',f,ins[M[0]] if M else l); continue
            # defined on a path from the mark to this undo
            seen=set();st=list(succ[M[0]])
            while st:
                j=st.pop()
                if j in seen or j==M[0]: continue
                seen.add(j)
                if j!=i: st+=succ[j]
            after=set().union(*[live[s] for s in succ[i]])
            for j in seen:
                if de[j] in after and not re.search(r'= (icmp|trunc|zext|and i|or i|sub i|add i|select i1 \S+, i\d|load i|call i|call double|fadd|phi i)',ins[j]):
                    bad+=1; print('LIVE',f.split('/')[-1],h[:70],ins[j][:110])
print('undo',tot,'bad',bad)
sys.exit(bad>0)
