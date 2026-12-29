import sys
from pathlib import Path

import coherentstats as cs
import leafstats as ls
from shellprice import mu, plane, settings


def collect(folder):
    old = ls.mu, cs.mu, ls.residual
    try:
        ls.mu = cs.mu = mu
        ls.residual = lambda u, r, q: cs.residual(u, r, plane if r else q)
        with settings():
            ls.collect(folder)
    finally:
        ls.mu, cs.mu, ls.residual = old


if __name__ == "__main__":
    collect(Path(sys.argv[1]))
