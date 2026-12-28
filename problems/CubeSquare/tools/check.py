"""Small host-graph checks. Edges are pairs (low endpoint, varying bit)."""
from itertools import combinations


def edges(d):
    for x in range(1 << d):
        for i in range(d):
            if not (x >> i) & 1:
                yield (x, i)


def closes(kept, x, i, d):
    for j in range(d):
        if i == j:
            continue
        y = x & ~(1 << j)
        if ((x ^ (1 << j), i) in kept and (y, j) in kept and
                (y | (1 << i), j) in kept):
            return True
    return False


def greedy(d):
    kept = set()
    for x, i in edges(d):
        if not closes(kept, x, i, d):
            kept.add((x, i))
    return kept


def check(d, kept):
    """Independent face enumeration, checking both freeness and coverage."""
    host = set(edges(d))
    if not kept <= host:
        return False, "edge outside the host"
    covered = set()
    for i, j in combinations(range(d), 2):
        for x in range(1 << d):
            if (x & ((1 << i) | (1 << j))) != 0:
                continue
            face = {(x,i), (x,j), (x | (1 << i),j), (x | (1 << j),i)}
            missing = face - kept
            if not missing:
                return False, "square already present"
            if len(missing) == 1:
                covered.update(missing)
    if covered != host - kept:
        return False, "uncovered host edge"
    return True, len(kept)


def main():
    for d in (2, 3, 4, 6, 8, 12):
        kept = greedy(d)
        host = set(edges(d))
        assert len(host) == d * 2**(d-1)
        assert check(d, kept) == (True, len(kept))
        assert check(d, kept - {min(kept)}) == (False, "uncovered host edge")
        assert check(d, kept | {min(host - kept)}) == (False, "square already present")
        print(f"d={d:2d}, host={len(host):5d}, greedy={len(kept):5d}, "
              f"edge-face pairs={(d-1)*len(host):6d}")
    print("Greedy examples only. No minimum or asymptotic improvement claimed.")


if __name__ == "__main__":
    main()
