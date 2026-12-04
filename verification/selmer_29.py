"""Evaluate the rational Fano half-trace on 176c2 at 71 modulo 29."""
import json

from selmer_37 import certificate


if __name__ == '__main__':
    row = certificate(71, 29)
    assert row['minimal_point'] == [20, 32] and row['point_order'] == 29
    assert all(mark['exponent'] == 8 for mark in row['markings'])
    print(json.dumps(row, indent=2, sort_keys=True))
