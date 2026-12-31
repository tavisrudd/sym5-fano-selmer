"""Use the two trace expansions with their original field data."""
from contextlib import chdir
import sys
sys.path.insert(0, "../relative29")
with chdir("../relative29"):
    import relative_primes as rp
    import relative_check as rc
