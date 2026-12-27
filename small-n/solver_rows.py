"""Decides with a constraint solver which n in 295..343 and 385..472 have a row (independent of search_rows.cpp).
Needs `pip install ortools`.   usage: python3 small-n/solver_rows.py"""
from ortools.sat.python import cp_model
def solve(n):
    m, arcs = cp_model.CpModel(), []
    for x in range(1, n + 1):                       # vertex 0 closes the row to a circuit
        arcs += [(0, x, m.NewBoolVar("")), (x, 0, m.NewBoolVar(""))]
        arcs += [(x, k ** 3 - x, m.NewBoolVar("")) for k in range(1, 11) if 1 <= k ** 3 - x <= n and k ** 3 != 2 * x]
    m.AddCircuit(arcs)
    s = cp_model.CpSolver(); r = s.Solve(m)
    return {cp_model.OPTIMAL: "ROW", cp_model.FEASIBLE: "ROW", cp_model.INFEASIBLE: "NONE"}.get(r, "UNKNOWN")
for n in list(range(295, 344)) + list(range(385, 473)):
    print(n, solve(n), flush=True)
