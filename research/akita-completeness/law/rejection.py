from math import ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'joint'))
import admission
for e in range(26000,60500,500):
    print(e,ceil(10**9*admission.raw(e)))
