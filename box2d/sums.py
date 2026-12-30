# the pieces of one part must add up to the part: python3 -I sums.py PROG... ; every cell compared
import re,subprocess,sys,collections
def run(c):
    t=subprocess.run(c,capture_output=True,text=True).stdout; assert 'COMPLETE' in t and 'NOT' not in t,c
    return collections.Counter({(int(a),int(b)):int(n) for a,b,n in re.findall(r'^m=(\d+) D=(\d+) clean=(\d+)',t,re.M)})
P=sys.argv[1:]; bad=0; tot=collections.Counter()
for k in range(5):
    w=run(P+['11','5',str(k)]); s=collections.Counter()
    for j in range(7): s+=run(P+['11','5',str(k),'16','7',str(j)])
    bad+=w!=s; tot+=w; print('part',k,'cores',sum(w.values()),'pieces equal' if w==s else 'DIFFERENT')
one=run(P); assert tot==one and not bad and sum(one.values())>1000; print('whole',sum(one.values()),'ok')
