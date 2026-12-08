"""Exact fixed-phase coordinates in Q(sqrt(3), sqrt(2*sqrt(3)))."""

from itertools import combinations, product


CENTERS = range(3)
SLOTS = range(6)
COLORS = frozenset(SLOTS)
ZERO = (0, 0, 0, 0)
UNIT_SQUARED = (16, 0, 0, 0)
NEAR_SQUARED = (64, -32, 0, 0)
# A coordinate (a,b,c,d) represents (a+b*s+c*t+d*s*t)/4,
# with s^2=3 and t^2=2*s. Products have denominator 16.
ORIGINS = ((ZERO, ZERO), ((4, 0, 0, 0), ZERO), ((2, 0, 0, 0), (0, 2, 0, 0)))
DIRECTIONS = (
    ((0, 2, 0, 0), (2, 0, 0, 0)),
    (ZERO, (4, 0, 0, 0)),
    ((0, -2, 0, 0), (2, 0, 0, 0)),
    ((0, -2, 0, 0), (-2, 0, 0, 0)),
    (ZERO, (-4, 0, 0, 0)),
    ((0, 2, 0, 0), (-2, 0, 0, 0)),
)
W = ("U", 0, 0, 1, 2, 1)
ENDPOINTS = tuple(("A", i, j) for i, j in product(CENTERS, SLOTS))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(first, second, factor=1):
    return tuple(
        tuple(a + factor * b for a, b in zip(x, y, strict=True))
        for x, y in zip(first, second, strict=True)
    )


def multiply(first, second):
    a, b, c, d = first
    e, f, g, h = second
    return (
        a * e + 3 * b * f + 6 * (c * h + d * g),
        a * f + b * e + 2 * (c * g + 3 * d * h),
        a * g + c * e + 3 * (b * h + d * f),
        a * h + d * e + b * g + c * f,
    )


def squared_norm(point):
    x, y = point
    return tuple(a + b for a, b in zip(multiply(x, x), multiply(y, y), strict=True))


def transverse(first, second):
    return multiply(first[0], second[1]) != multiply(first[1], second[0])


def sign(integer):
    return (integer > 0) - (integer < 0)


def surd_sign(a, b):
    """Sign of a+b*sqrt(3), using only integer comparisons."""
    if a == 0 or b == 0 or sign(a) == sign(b):
        return sign(a + b)
    return sign(a) * sign(a * a - 3 * b * b)


def geometry():
    core = {}
    for i in CENTERS:
        core["X", i] = ORIGINS[i]
        for j in SLOTS:
            require(squared_norm(DIRECTIONS[j]) == UNIT_SQUARED, "nonunit direction")
            core["A", i, j] = add(ORIGINS[i], DIRECTIONS[j])
            core["B", i, j] = add(core["A", i, j], DIRECTIONS[(j + 1) % 6])

    reflected = {}
    for i, k in combinations(CENTERS, 2):
        m = 3 - i - k
        reflected_center = add(add(ORIGINS[i], ORIGINS[k]), ORIGINS[m], -1)
        for j in SLOTS:
            reflected["D", m, j] = add(reflected_center, DIRECTIONS[j])

    auxiliary = {}
    short_pairs = []
    near_pairs = []
    for left, right in combinations(ENDPOINTS, 2):
        _, i, j = left
        _, k, l = right
        if i == k:
            continue
        p, q = core[left], core[right]
        a, b, c, d = squared_norm(add(q, p, -1))
        require((c, d) == (0, 0), "endpoint distance outside Q(s)")
        if surd_sign(a - 64, b) <= 0:
            short_pairs.append((left, right))
        if (a, b, c, d) != NEAR_SQUARED:
            continue
        near_pairs.append((left, right))
        v_x, v_y = add(ORIGINS[k], ORIGINS[i], -1)
        midpoint_numerator = add(p, q)
        require(all(a % 2 == 0 for axis in midpoint_numerator for a in axis), "half midpoint coefficient")
        midpoint = tuple(tuple(a // 2 for a in axis) for axis in midpoint_numerator)
        perpendicular = (tuple(-a for a in v_y), v_x)
        require(all((a % 2, b % 2, c, d) == (0, 0, 0, 0) for a, b, c, d in perpendicular),
                "unexpected perpendicular coefficient")
        altitude = tuple((0, 0, a // 2, b // 2) for a, b, _, _ in perpendicular)
        for side in (-1, 1):
            auxiliary["U", i, j, k, l, side] = add(midpoint, altitude, side)
    return core, reflected, auxiliary, short_pairs, near_pairs


def graph(points):
    require(len(set(points.values())) == len(points), "coincident vertices")
    edges = set()
    exclusions = {point: set() for point in points}
    for left, right in combinations(points, 2):
        difference = add(points[right], points[left], -1)
        if squared_norm(difference) != UNIT_SQUARED:
            continue
        edges.add(frozenset((left, right)))
        for source, target in ((left, right), (right, left)):
            if source[0] == "A" and transverse(DIRECTIONS[source[2]], difference):
                exclusions[target].add(source)
    return edges, exclusions
