# negative control: TH just above the known minimum 4*68/81 = 3.3580 must NOT close everywhere
import sys, time
from fractions import Fraction as Fr
from genbb import build
from s8 import CASES, CVF
stuck=0; t0=time.time()
for ci in range(len(CASES)):
    P,C=build(CASES[ci],CVF,Fr(340,100))
    n,done,bad=P.run(8, minw=1e-3, log=10**9)
    if (not done) or bad: stuck+=1
print('TH=3.40: cases not closed:',stuck,'of',len(CASES),f'{time.time()-t0:.0f}s')
