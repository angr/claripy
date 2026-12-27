# pylint: disable=missing-class-docstring,no-self-use
from __future__ import annotations

import math
import struct
import unittest
from hashlib import blake2b

import claripy
from claripy.annotation import SimplificationAvoidanceAnnotation, StridedIntervalAnnotation
from claripy.ast.base import Base
from claripy.fp import FSORT_DOUBLE


class EliminatableAnnotation(claripy.Annotation):
    def __hash__(self):
        return 0x1234

    def __eq__(self, other):
        return isinstance(other, EliminatableAnnotation)


def _reference_arg_serialize(arg) -> bytes:
    # Independent reimplementation of Base._arg_serialize, used as the oracle.
    if isinstance(arg, Base):
        return arg._hash.to_bytes(8, "little", signed=False)
    if arg is None:
        return b"\x0f"
    if arg is True:
        return b"\x1f"
    if arg is False:
        return b"\x2e"
    if isinstance(arg, int):
        return arg.to_bytes((arg.bit_length() + 15) // 8, "little", signed=True)
    if isinstance(arg, str):
        return arg.encode()
    if isinstance(arg, float):
        if math.isnan(arg):
            return b"nan"
        if math.isinf(arg):
            return b"inf" if arg > 0 else b"-inf"
        if arg == 0.0 and math.copysign(1, arg) < 0:
            return b"-0.0"
        return struct.pack("d", arg)
    if isinstance(arg, tuple):
        return b"".join(b"<" + _reference_arg_serialize(a) + b">" for a in arg)
    return hash(arg).to_bytes(8, "little", signed=True)


def _reference_ast_serialize(op, args, annotations, length) -> bytes:
    # The original _ast_serialize implementation.
    serialized_args = b"".join(b"<" + _reference_arg_serialize(a) + b">" for a in args)
    serialized_annotations = b"".join(b"(" + _reference_arg_serialize(a) + b")" for a in annotations)
    serialized_length = b"" if length is None else length.to_bytes(8, "little", signed=False)
    return b"{" + op.encode() + serialized_args + serialized_annotations + serialized_length + b"}"


class TestASTSerialize(unittest.TestCase):
    def test_ast_serialize_matches_reference(self):
        x = claripy.BVS("x", 32, explicit_name=True)
        y = claripy.BVS("y", 32, explicit_name=True)
        f = claripy.FPV(1.5, FSORT_DOUBLE)
        annotations = (
            SimplificationAvoidanceAnnotation(),
            StridedIntervalAnnotation(1, 0, 10),
            EliminatableAnnotation(),
        )

        arg_sets = [
            (),
            (x,),
            (x, y),
            (x, y, x + y, x[15:0]),
            (5, 32),
            (0, -1, 255, -256, 2**70, -(2**70)),
            ("", "abc", "unicode \u00e9"),
            (b"", b"abc", b"\x00\xff"),
            (0.0, -0.0, 1.25, -2.5, float("inf"), float("-inf"), float("nan")),
            (True, False, None),
            ((), (1, "a", None), (x, (y, 2)), ((True, False), (b"z",))),
            (FSORT_DOUBLE, f, 1.5, FSORT_DOUBLE),
            (x, 1, "s", b"b", 1.5, True, False, None, (1, "a"), y),
        ]
        annotation_sets = [(), annotations[:1], annotations]
        lengths = [None, 0, 1, 8, 32, 2**40]

        for op in ("__add__", "BVV", "FPV", "Extract"):
            for args in arg_sets:
                for annos in annotation_sets:
                    for length in lengths:
                        expected = _reference_ast_serialize(op, args, annos, length)
                        assert Base._ast_serialize(op, args, annos, length) == expected

    def test_ast_serialize_of_existing_asts(self):
        x = claripy.BVS("x", 32)
        f = claripy.FPS("f", FSORT_DOUBLE)
        asts = [
            x,
            claripy.BVV(1, 32),
            claripy.BVV(b"abc"),
            x + 1,
            claripy.Extract(7, 0, x),
            claripy.If(x > 1, x, x + 2).annotate(SimplificationAvoidanceAnnotation()),
            f,
            f + claripy.FPV(-0.0, FSORT_DOUBLE),
            claripy.fpToFP(x, FSORT_DOUBLE),
            claripy.StringS("s") + claripy.StringV("hello"),
            claripy.BoolS("b") & True,
        ]
        seen = set()
        stack = list(asts)
        while stack:
            ast = stack.pop()
            if not isinstance(ast, Base) or id(ast) in seen:
                continue
            seen.add(id(ast))
            expected = _reference_ast_serialize(ast.op, ast.args, ast.annotations, ast.length)
            assert Base._ast_serialize(ast.op, ast.args, ast.annotations, ast.length) == expected
            # The AST hash is derived from the serialization.
            assert ast.hash() == struct.unpack("Q", blake2b(expected, digest_size=8).digest())[0]
            stack.extend(ast.args)
        assert len(seen) > len(asts)


class TestASTConstruction(unittest.TestCase):
    def _assert_metadata(
        self, ast, *, variables, errored, depth, symbolic, annotations, uneliminatable_annotations=frozenset()
    ):
        assert ast.variables == variables
        assert ast._errored == errored
        assert ast.depth == depth
        assert ast.symbolic is symbolic
        assert ast.annotations == annotations
        assert ast._uneliminatable_annotations == uneliminatable_annotations
        expected = _reference_ast_serialize(ast.op, ast.args, ast.annotations, ast.length)
        assert ast.hash() == struct.unpack("Q", blake2b(expected, digest_size=8).digest())[0]

    def test_hashcons_cache_hit_preserves_metadata(self):
        x = claripy.BVS("hx", 32)
        y = claripy.BVS("hy", 32)
        anno = SimplificationAvoidanceAnnotation()

        inner = (x + y).annotate(anno)
        first = Base("__mul__", (inner, x - y, 3), annotations=(anno,))
        variables = x.variables | y.variables
        self._assert_metadata(
            first,
            variables=variables,
            errored=set(),
            depth=3,
            symbolic=True,
            annotations=(anno,),
            uneliminatable_annotations=frozenset({anno}),
        )

        # Same arguments (also as a list) must return the cached object with identical metadata.
        for args in ((inner, x - y, 3), [inner, x - y, 3]):
            again = Base("__mul__", args, annotations=(anno,))
            assert again is first
            self._assert_metadata(
                again,
                variables=variables,
                errored=set(),
                depth=3,
                symbolic=True,
                annotations=(anno,),
                uneliminatable_annotations=frozenset({anno}),
            )

        # Lookup by a precomputed hash is also a cache hit.
        by_hash = Base("__mul__", (inner, x - y, 3), annotations=(anno,), hash=first.hash())
        assert by_hash is first
        self._assert_metadata(
            by_hash,
            variables=variables,
            errored=set(),
            depth=3,
            symbolic=True,
            annotations=(anno,),
            uneliminatable_annotations=frozenset({anno}),
        )

        # Public constructors hit the cache as well.
        assert (x + y) is (x + y)
        assert (x + y).depth == 2

    def test_hashcons_cache_miss_computes_metadata(self):
        x = claripy.BVS("mx", 32)
        y = claripy.BVS("my", 32)
        x._errored.add("backend_x")
        y._errored.add("backend_y")

        fresh = Base("__sub__", (x + 1, y * 2))
        self._assert_metadata(
            fresh,
            variables=x.variables | y.variables,
            errored={"backend_x", "backend_y"},
            depth=3,
            symbolic=True,
            annotations=(),
        )

        explicit = Base(
            "__xor__", (x, y), variables=frozenset({"given"}), add_variables={"added"}, errored={"given_backend"}
        )
        self._assert_metadata(
            explicit,
            variables=frozenset({"given", "added"}),
            errored={"given_backend"},
            depth=2,
            symbolic=True,
            annotations=(),
        )
        explicit_again = Base("__xor__", (x, y), variables=frozenset({"given"}), add_variables={"added"})
        assert explicit_again is explicit
        assert explicit_again.variables == frozenset({"given", "added"})
        assert explicit_again._errored == {"given_backend"}

        added = Base("__or__", (x, y), add_variables={"added_only"})
        assert added.variables == x.variables | y.variables | {"added_only"}
        assert Base("__or__", (x, y), add_variables={"added_only"}) is added

    def test_concrete_folding_preserves_metadata(self):
        a = claripy.BVV(2, 8)
        b = claripy.BVV(3, 8)

        folded = a + b
        assert folded.op == "BVV"
        assert folded.args == (5, 8)
        self._assert_metadata(folded, variables=frozenset(), errored=set(), depth=1, symbolic=False, annotations=())
        assert folded is claripy.BVV(5, 8)

        nested = ((a * b) ^ (a << 1)) - claripy.RotateRight(b, 2)
        assert nested.op == "BVV"
        self._assert_metadata(nested, variables=frozenset(), errored=set(), depth=1, symbolic=False, annotations=())

        # Eliminatable annotations do not prevent folding and are dropped by it.
        annotated = a.annotate(EliminatableAnnotation()) + b
        assert annotated.op == "BVV"
        self._assert_metadata(annotated, variables=frozenset(), errored=set(), depth=1, symbolic=False, annotations=())

        # Non-eliminatable annotations prevent folding; the result records them as uneliminatable.
        keep = SimplificationAvoidanceAnnotation()
        kept = a.annotate(keep) + b
        assert kept.op == "__add__"
        self._assert_metadata(
            kept,
            variables=frozenset(),
            errored=set(),
            depth=2,
            symbolic=False,
            annotations=(),
            uneliminatable_annotations=frozenset({keep}),
        )
        assert a.annotate(keep) + b is kept


if __name__ == "__main__":
    unittest.main()
