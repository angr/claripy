# pylint: disable=missing-class-docstring,no-self-use
from __future__ import annotations

import ctypes
import unittest

import claripy
from claripy.backends.backend_z3 import _fpa_sign_ctype


class TestZ3FpaSignCtype(unittest.TestCase):
    def test_eval_symbolic_fp_positive_and_negative(self):
        for sort, neg_val, pos_val in (
            (claripy.FSORT_FLOAT, -3.5, 2.25),
            (claripy.FSORT_DOUBLE, -12.75, 0.125),
        ):
            neg_sym = claripy.FPS(f"neg_{sort.length}", sort)
            s_neg = claripy.Solver()
            s_neg.add(neg_sym == claripy.FPV(neg_val, sort))
            assert s_neg.eval(neg_sym, 1)[0] == neg_val

            pos_sym = claripy.FPS(f"pos_{sort.length}", sort)
            s_pos = claripy.Solver()
            s_pos.add(pos_sym == claripy.FPV(pos_val, sort))
            assert s_pos.eval(pos_sym, 1)[0] == pos_val

    def test_abstract_fp_encoded_val_positive_and_negative(self):
        backend = claripy.backends.z3
        ctx = backend._context.ref()

        cases = (
            (claripy.FPV(-2.0, claripy.FSORT_FLOAT), 0xC0000001),
            (claripy.FPV(2.0, claripy.FSORT_FLOAT), 0x40000001),
            (claripy.FPV(-2.0, claripy.FSORT_DOUBLE), 0xC000000000000001),
            (claripy.FPV(2.0, claripy.FSORT_DOUBLE), 0x4000000000000001),
        )
        for fpv, expected_bits in cases:
            z3_ast = backend.convert(fpv)
            encoded = backend._abstract_fp_encoded_val(ctx, z3_ast.as_ast())
            assert encoded == expected_bits

    def test_fpa_sign_ctype_compatibility(self):
        detected = _fpa_sign_ctype()
        assert detected in (ctypes.c_bool, ctypes.c_int, ctypes.c_long)

        class _FakeCFunc:
            argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_int))

        class _FakeElem:
            f = _FakeCFunc()

        fake_elem = _FakeElem()

        def _legacy_wrapper(a, b, c, _elem=fake_elem):
            return (a, b, c, _elem)

        assert _fpa_sign_ctype(_legacy_wrapper) is ctypes.c_int
        assert _fpa_sign_ctype(lambda: None) is ctypes.c_bool


if __name__ == "__main__":
    unittest.main()
