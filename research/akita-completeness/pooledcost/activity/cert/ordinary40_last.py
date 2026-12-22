from estimates import interior
from last_column import last

for end in (None, 65, 109):
    last(interior(108, 40, end), 24)
