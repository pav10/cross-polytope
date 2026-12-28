#!/bin/bash
# resume run (28 Dec): core 1: axis descents on the 93 never-attempted unreached strata, then free basin hopping;
# core 2: repeated axis descents (REPS=6, wider noise) on the 79 attempted-but-unreached strata.
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
( SIDS=660,661,667,668,669,670,671,672,673,674,675,676,677,680,683,685,687,688,689,690,691,693,694,695,696,697,698,699,700,702,703,704,705,706,707,708,710,711,712,713,714,715,716,717,720,721,722,723,724,736,737,754,763,765,775,779,780,781,787,793,796,797,801,803,804,805,806,808,817,818,819,820,822,823,824,825,826,827,829,831,833,835,836,837,842,843,844,853,859,862,863,864,888 REPS=2 SHUFFLE=1 BH=1 timeout 950 python3 -u minmap.py axis 31 900 results/r5_axis2.jsonl
  timeout 650 python3 -u minmap.py hopfree 32 600 results/r5_hopfree.jsonl; echo CORE1DONE ) > logs/run_c1.log 2>&1 &
( SIDS=22,23,24,27,28,32,33,40,41,43,46,48,53,54,55,59,63,64,72,73,76,78,82,84,85,86,87,89,90,95,105,107,115,121,130,135,136,137,139,142,143,150,151,152,155,160,174,175,197,220,224,234,251,258,266,272,283,287,301,361,363,380,381,399,427,438,439,469,474,503,523,547,551,562,567,573,575,635,637 REPS=6 SHUFFLE=1 SIGMA=0.3 BH=1 timeout 1550 python3 -u minmap.py axis 33 1500 results/r5_axis3.jsonl; echo CORE2DONE ) > logs/run_c2.log 2>&1 &
wait
echo ALLDONE
