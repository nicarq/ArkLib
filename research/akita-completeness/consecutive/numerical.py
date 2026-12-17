import sys
from run_cases import Path,run
from new import keys
for name,seeds in [('series',[0]*8),('draw',keys())]:
    folder=Path(name)
    folder.mkdir(exist_ok=True)
    for i,key in enumerate(seeds):run(folder,i,key,['./rank','--projection'])
