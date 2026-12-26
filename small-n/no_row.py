"""Sizes n < 473 with no row for a simple reason: a number with at most one possible neighbour must be an
end of the row, a row has only two ends, and for n >= 2 every number needs a neighbour."""
no = []
for n in range(2, 473):
    deg = [sum(1 for k in range(1, 11) if 1 <= k ** 3 - x <= n and k ** 3 != 2 * x) for x in range(1, n + 1)]
    if min(deg) == 0 or sum(d <= 1 for d in deg) > 2:
        no.append(n)
open_ = [n for n in range(2, 473) if n not in no]
def runs(l):
    out = []
    for n in l:
        if out and out[-1][1] == n - 1: out[-1][1] = n
        else: out.append([n, n])
    return out
print("no row:", runs(no)); print("not excluded by this argument:", runs(open_), len(open_), "values")
