"""The 9 core-case vectors of stratum 15 (norm <= 5/3), relabelled frame coordinates (STRATUM15 §1)."""
from fractions import Fraction as Fr
t = Fr(1, 3); h = Fr(1, 2); s6 = Fr(1, 6)
NAMED = {'A+': (h, t, t, -s6), 'A-': (-h, t, t, -s6), 'D2': (0, -2*t, t, t), 'D3': (0, t, -2*t, t), 'D4': (0, t, t, -2*t),
         'al+': (h, 2*t, -t, s6), 'al-': (-h, 2*t, -t, s6), 'be+': (h, -t, 2*t, s6), 'be-': (-h, -t, 2*t, s6)}
