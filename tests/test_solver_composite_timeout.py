# pylint: disable=missing-class-docstring,no-self-use,protected-access
from __future__ import annotations

import unittest

import claripy


class TestSolverCompositeTimeout(unittest.TestCase):
    def test_solver_composite_accepts_timeout_and_max_memory(self):
        s = claripy.SolverComposite(timeout=1500, max_memory=2048, track=True)
        assert s.timeout == 1500
        assert s.max_memory == 2048

        x = claripy.BVS("x", 32)
        y = claripy.BVS("y", 32)
        s.add(x == 10)
        s.add(y == 20)
        assert s.satisfiable()
        assert s.eval(x + y, 1)[0] == 30
        assert all(child.timeout == 1500 for child in s._solver_list)
        assert all(child.max_memory == 2048 for child in s._solver_list)

    def test_solver_composite_preserves_or_overrides_template_solver_limits(self):
        tpl = claripy.Solver(timeout=4000, max_memory=8192)

        inherited = claripy.SolverComposite(template_solver=tpl)
        assert inherited.timeout == 4000
        assert inherited.max_memory == 8192

        overridden = claripy.SolverComposite(template_solver=tpl, timeout=750)
        assert overridden.timeout == 750
        assert overridden.max_memory == 8192
        # Caller's template_solver instance is not mutated in place
        assert tpl.timeout == 4000
