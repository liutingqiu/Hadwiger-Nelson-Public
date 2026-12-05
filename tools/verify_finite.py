#!/usr/bin/env python3
"""Check exact graph geometry, a five-color witness, CNF encoding and a RUP proof.

This independent, standard-library verifier accepts the positive-hint RUP subset
of text LRAT used by this release; it intentionally rejects RAT steps.
"""

from __future__ import annotations

from fractions import Fraction
import gzip
from itertools import combinations
import json
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def square(coefficients: list[int], radicals: list[int]) -> list[int]:
    result = [0] * len(coefficients)
    terms = [(i, c) for i, c in enumerate(coefficients) if c]
    for i, a in terms:
        for j, b in terms:
            factor = 1
            common = i & j
            for bit, radical in enumerate(radicals):
                if common & (1 << bit):
                    factor *= radical
            result[i ^ j] += a * b * factor
    return result


def unit_distance(p: list, q: list, radicals: list[int]) -> bool:
    numerators, denominators = [], []
    for axis in range(2):
        a, da = p[axis]
        b, db = q[axis]
        numerators.append(square([x * db - y * da for x, y in zip(a, b)], radicals))
        denominators.append((da * db) ** 2)
    dx, dy = denominators
    return all(
        numerators[0][i] * dy + numerators[1][i] * dx == (dx * dy if i == 0 else 0)
        for i in range(len(numerators[0]))
    )


def read_cnf(path: Path) -> tuple[int, list[tuple[int, ...]]]:
    header = None
    clauses, pending = [], []
    with gzip.open(path, "rt", encoding="ascii") as stream:
        for line in stream:
            tokens = line.split()
            if not tokens or tokens[0] == "c":
                continue
            if tokens[0] == "p":
                require(header is None and tokens[1] == "cnf" and len(tokens) == 4, "Bad CNF header")
                header = (int(tokens[2]), int(tokens[3]))
                continue
            require(header is not None, "Missing CNF header")
            for token in tokens:
                literal = int(token)
                if literal == 0:
                    clauses.append(tuple(pending))
                    pending = []
                else:
                    require(abs(literal) <= header[0], "CNF literal outside declared range")
                    pending.append(literal)
    require(header is not None and not pending and len(clauses) == header[1], "Incomplete CNF")
    return header[0], clauses


def check_encoding(n: int, edges: list[tuple[int, int]], clauses: list[tuple[int, ...]]) -> None:
    k = 4
    expected = [tuple(v * k + c + 1 for c in range(k)) for v in range(n)]
    expected.extend((-(u * k + c + 1), -(v * k + c + 1)) for u, v in edges for c in range(k))
    require(clauses[:len(expected)] == expected, "CNF does not encode this graph")
    pins = clauses[len(expected):]
    require(len(pins) <= k and all(len(clause) == 1 and clause[0] > 0 for clause in pins), "Unsupported extra clauses")
    vertices = [(clause[0] - 1) // k for clause in pins]
    colors = [(clause[0] - 1) % k for clause in pins]
    require(len(set(vertices)) == len(vertices) and len(set(colors)) == len(colors), "Invalid clique pins")
    edge_set = {tuple(sorted(edge)) for edge in edges}
    require(all(tuple(sorted(pair)) in edge_set for pair in combinations(vertices, 2)), "Pins do not form a clique")


def check_rup(clause: tuple[int, ...], hints: list[int], active: dict[int, tuple[int, ...]]) -> None:
    assignment: dict[int, bool] = {}
    for literal in clause:
        variable, value = abs(literal), literal < 0
        if variable in assignment and assignment[variable] != value:
            return  # Tautological clause.
        assignment[variable] = value
    for hint in hints:
        require(hint > 0 and hint in active, "Unknown or unsupported LRAT hint")
        unresolved = set()
        satisfied = False
        for literal in active[hint]:
            value = assignment.get(abs(literal))
            if value is None:
                unresolved.add(literal)
            elif value == (literal > 0):
                satisfied = True
                break
        require(not satisfied, "RUP hint is already satisfied")
        if not unresolved:
            return
        require(len(unresolved) == 1, "RUP hint is not unit")
        literal = unresolved.pop()
        assignment[abs(literal)] = literal > 0
    raise ValueError("RUP hints did not derive a contradiction")


def verify_lrat(clauses: list[tuple[int, ...]], lines: Iterable[str]) -> dict[str, int]:
    active = dict(enumerate(clauses, start=1))
    last_added = len(clauses)
    additions = records = 0
    empty_derived = False
    for line in lines:
        tokens = line.split()
        if not tokens or tokens[0] == "c":
            continue
        records += 1
        if len(tokens) > 1 and tokens[1] == "d":
            require(tokens[-1] == "0", "Unterminated deletion")
            for token in tokens[2:-1]:
                active.pop(int(token), None)
            continue
        identifier = int(tokens[0])
        require(identifier > last_added, "LRAT addition identifiers must increase")
        values = [int(token) for token in tokens[1:]]
        require(values and values[-1] == 0, "Unterminated LRAT addition")
        split = values.index(0)
        clause, hints = tuple(values[:split]), values[split + 1:-1]
        require(all(hint > 0 for hint in hints), "Only positive RUP hints are supported")
        check_rup(clause, hints, active)
        active[identifier] = clause
        last_added = identifier
        additions += 1
        empty_derived = empty_derived or not clause
    require(empty_derived, "Proof did not derive the empty clause")
    return {"proof_records": records, "rup_additions": additions}


def main() -> None:
    directory = ROOT / "data" / "finite"
    graph = json.loads((directory / "graph_1614.json").read_text())
    points, radicals = graph["points"], graph["radicals"]
    edges = [tuple(edge) for edge in graph["edges"]]
    n = len(points)
    require(radicals == [3, 5, 7, 11], "Unexpected multiquadratic basis")
    require(n == graph["n_vertices"] == 1614 and len(edges) == graph["n_edges"] == 9953, "Unexpected graph size")
    for point in points:
        require(len(point) == 2, "Malformed point")
        for coefficients, denominator in point:
            require(len(coefficients) == 16 and all(type(c) is int for c in coefficients), "Malformed coefficients")
            require(type(denominator) is int and denominator > 0, "Invalid denominator")
    canonical = {tuple(Fraction(c, denominator) for coefficients, denominator in point for c in coefficients) for point in points}
    require(len(canonical) == n, "Repeated geometric vertex")
    require(len({tuple(sorted(edge)) for edge in edges}) == len(edges), "Repeated edge")
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, "Invalid edge")
        require(unit_distance(points[u], points[v], radicals), f"Non-unit edge: {u}, {v}")
    witness = json.loads((directory / "graph_1614_k5_witness.json").read_text())["colors"]
    require(len(witness) == n and all(type(c) is int and 0 <= c < 5 for c in witness), "Malformed five-color witness")
    require(all(witness[u] != witness[v] for u, v in edges), "Invalid five-color witness")
    variables, clauses = read_cnf(directory / "graph_1614_k4.cnf.gz")
    require(variables == n * 4, "Unexpected variable count")
    check_encoding(n, edges, clauses)
    with gzip.open(directory / "graph_1614_k4.lrat.gz", "rt", encoding="ascii") as stream:
        proof = verify_lrat(clauses, stream)
    print(json.dumps({"vertices": n, "edges": len(edges), "exact_unit_edges": "pass", "five_color_witness": "pass", "four_color_unsat": "pass", **proof}))


if __name__ == "__main__":
    main()
