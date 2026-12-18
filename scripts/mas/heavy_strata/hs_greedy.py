import subprocess, os, sys, re
sid=sys.argv[1]; n=int(sys.argv[2]); thr=float(sys.argv[3]); R=sys.argv[4] if len(sys.argv)>4 else '300'
keep=list(range(n))
def run(k):
    env=dict(os.environ,HSFILT='frac',HSKEEP=','.join(map(str,k)))
    o=subprocess.run(['python3','hs_descent.py',sid,'2',R,'7'],env=env,capture_output=True,text=True,timeout=300).stdout
    m=re.search(r'best ([0-9.]+) best admissible',o); return float(m.group(1)) if m else 0
for i in list(range(n))[::-1]:
    t=[j for j in keep if j!=i]; v=run(t)
    print(i,'drop ->',v,flush=True)
    if v>=thr: keep=t
print('KEEP',keep, run(keep))
env=dict(os.environ,HSFILT='frac',HSKEEP=','.join(map(str,keep)),HSLIST='1')
print(subprocess.run(['python3','hs_descent.py',sid,'2','5','7'],env=env,capture_output=True,text=True).stdout.splitlines()[0:2])
