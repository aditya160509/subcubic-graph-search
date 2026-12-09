import sys
fn,c,out=sys.argv[1],float(sys.argv[2]),sys.argv[3]
L=open(fn).read().split(); h,n=int(L[0]),int(L[1]); v=list(map(int,L[2:])); NT=len(v)//n
rows=[v[i*NT:(i+1)*NT] for i in range(n)]
with open(out,'w') as f:
    f.write(f"{h} {n}\n")
    for r in rows:
        m=max(r); f.write(" ".join(str(x if (x<0 or x>=c*m) else 0) for x in r)+"\n")
