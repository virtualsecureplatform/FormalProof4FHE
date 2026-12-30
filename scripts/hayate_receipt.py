"""Independent replay of a hayate_codes PRSLOG01 receipt (standard library only)."""

from dataclasses import dataclass
from hashlib import shake_256
from struct import Struct, iter_unpack, pack

P = 2**64 - 2**32 + 1
ZERO = (0,) * 6
ONE = (1, 0, 0, 0, 0, 0)
E = Struct("<6Q")
SETUP = b"hayate/prs/setup/v1"
CHAIN = b"hayate/prs/chain/v1"
DRAW = b"hayate/prs/draw/v1"
BLOCK = b"hayate/prs/weight-block/v2"
VECTOR = b"hayate/prs/weight-vector/v2"


def check(ok, context):
    if not ok:
        raise ValueError(context)


def u64(x):
    return pack("<Q", x)


def add(x, y):
    return tuple((a + b) % P for a, b in zip(x, y, strict=True))


def scale(x, k):
    return tuple(a * k % P for a in x)


def mul(x, y):
    # Polynomial arithmetic in the basis 1, X, ..., X^5 modulo X^6 - 7.
    c = [0] * 11
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            c[i + j] += a * b
    for i in range(5):
        c[i] += 7 * c[i + 6]
    return tuple(a % P for a in c[:6])


def dot(xs, ys):
    result = ZERO
    for x, y in zip(xs, ys, strict=True):
        result = add(result, mul(x, y))
    return result


def equality(z):
    # Boolean index bits run from least to most significant.
    result = [ONE]
    for x in z:
        result = [mul(r, a) for a in (add(ONE, scale(x, -1)), x) for r in result]
    return result


def encoded(values):
    return b"".join(E.pack(*x) for x in values)


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.offset = 0

    def take(self, n):
        pos = self.offset
        self.offset += n
        check(0 <= n and self.offset <= len(self.data), f"truncated record at {pos}")
        return self.data[pos:self.offset]

    def number(self, n=8):
        return int.from_bytes(self.take(n), "little")

    def length(self):
        # bincode standard unsigned vector length.
        tag = self.number(1)
        if tag <= 250:
            return tag
        check(tag in (251, 252, 253), "unexpected vector length tag")
        return self.number(1 << (tag - 250))

    def vector(self, read):
        return [read() for _ in range(self.length())]

    def ext(self):
        check(self.length() == 6, "wrong extension degree")
        return tuple(c % P for c in E.unpack(self.take(48)))

    def digest(self):
        return bytes(self.take(64))

    def finish(self):
        check(self.offset == len(self.data), f"trailing bytes at {self.offset}")


@dataclass
class Round:
    answers: list
    polys: list
    symbols: list
    siblings: list


def proof(data):
    wire = Reader(data)
    roots = wire.vector(wire.digest)
    rounds = wire.vector(lambda: Round(
        wire.vector(wire.ext), wire.vector(lambda: (wire.ext(), wire.ext())),
        wire.vector(lambda: wire.number() % P), wire.vector(wire.digest)))
    table = wire.vector(wire.ext)
    wire.finish()
    return roots, rounds, table


@dataclass
class Stage:
    k: int
    rows: int
    blowup: int
    width: int
    samples: int
    draws: int
    root: int
    weights: memoryview

    @property
    def n(self):
        return self.k * self.blowup

    @property
    def m(self):
        return self.k.bit_length() - 1

    @property
    def depth(self):
        return self.rows.bit_length() - 1


def parse_setup(data, geometry):
    r = Reader(data)
    check(r.take(len(SETUP)) == SETUP, "setup domain")
    stages = []
    for row in geometry:
        k, rows, b, width, samples, draws, root = (r.number() for _ in range(7))
        expected = (row["k"], row["rows"], row["n"], row["width"], row["samples"],
                    row["draws"], row["root"])
        check((k, rows, k*b, width, samples, draws, root) == expected, "setup differs from live plan")
        weights = r.take(8 * k * b * (width - 1))
        check(all(x < P for x, in iter_unpack("<Q", weights)), "noncanonical setup weight")
        stages.append(Stage(k, rows, b, width, samples, draws, root, weights))
    r.finish()
    return stages


class Tape(Reader):
    def __init__(self, data):
        super().__init__(data)
        self.hashes = 0
        self.names = []
        self.frames = []
        self.state = None

    def hashed(self, expected=None):
        check(self.take(1) == b"H", f"missing hash at {self.offset-1}")
        msg = self.take(self.number())
        digest = self.digest()
        if expected is not None:
            check(msg == expected, f"wrong hash preimage at call {self.hashes}")
        check(shake_256(msg).digest(64) == digest, f"wrong digest at call {self.hashes}")
        self.hashes += 1
        return msg, digest

    def frame(self, tag, payload=None):
        msg, digest = self.hashed()
        r = Reader(msg)
        check(r.take(len(CHAIN)) == CHAIN and r.digest() == self.state,
              f"broken chain before {tag}")
        check(r.number(1) == tag, f"expected frame {tag}")
        body = r.take(r.number())
        r.finish()
        check(payload is None or payload == body, f"wrong payload on frame {tag}")
        self.state = digest
        self.frames.append(tag)
        return body

    def draw(self, tag, count):
        self.frame(tag, u64(count))
        buf = bytearray()
        while self.data[self.offset:self.offset+1] == b"X":
            self.take(1)
            check(self.digest() == self.state, "wrong XOF address")
            buf.extend(self.take(8))
        check(shake_256(DRAW + self.state).digest(len(buf)) == buf, "wrong challenge bytes")
        if count:
            self.names.append(self.state)
        words = [v for v, in iter_unpack("<Q", buf)]
        if tag == 4:
            check(len(words) == count, "index word count")
            return words
        kept = [v for v in words if v < P]
        check(len(kept) == 6*count and (words[-1] < P if count else not words),
              f"incorrect rejection sampling on frame {tag}")
        return [tuple(kept[i:i+6]) for i in range(0, len(kept), 6)]

    def points(self, s):
        raw = self.draw(3, s.m * s.samples)
        return [raw[i:i+s.m] for i in range(0, len(raw), s.m)]

    def statement(self, k, chunked):
        if not chunked:
            root = bytes(self.frame(0))
            values = self.frame(1)
        else:
            # Parallel blocks can arrive in any order. The header commits
            # to their output digests in global index order.
            pieces = {}
            for _ in range((k + 255)//256):
                msg, digest = self.hashed()
                r = Reader(msg)
                check(r.take(len(BLOCK)) == BLOCK, "wrong weight block domain")
                i, n = r.number(), r.number()
                check(i not in pieces and i*256 < k and n == min(k-i*256, 256),
                      "wrong weight block index or length")
                pieces[i] = r.take(n*48), digest
                r.finish()
            vs, hs = zip(*(pieces[i] for i in range(len(pieces))))
            _, vector = self.hashed(VECTOR + pack("<QQQ", 6, 256, k) + b"".join(hs))
            values = b"".join(vs)
            root = bytes(self.frame(0))
            self.frame(13, vector)
        check(len(root) == 64, "invalid root size")
        return root, fields(values, k)

    def authenticate(self, stage, row, ids, root, base):
        start = self.hashes
        width = stage.rows * (1 if base else 6)
        check(len(row.symbols) == width * len(ids), "wrong number of symbols")
        nodes, columns = [], []
        for pos, i in enumerate(ids):
            column = row.symbols[width*pos:width*(pos+1)]
            payload = pack(f"<{width}Q", *column)
            _, digest = self.hashed(b"PRS-col1" + pack("<QQ", i, width) + payload)
            nodes.append((i, digest))
            columns.append([(x,) + ZERO[1:] for x in column] if base else list(E.iter_unpack(payload)))
        aux = iter(row.siblings)
        for level in range(1, stage.n.bit_length()):
            parents = []
            children = dict(nodes)
            for parent in sorted({i//2 for i in children}):
                pair = []
                for pos in (2*parent, 2*parent+1):
                    child = children[pos] if pos in children else next(aux, None)
                    check(child is not None, "missing sibling")
                    pair.append(child)
                _, digest = self.hashed(pack("<BBI", 1, level, parent) + b"".join(pair))
                parents.append((parent, digest))
            nodes = parents
        check(nodes == [(0, root)] and next(aux, None) is None, "Merkle check failed")
        check(self.hashes-start+1 == 2*len(ids)+len(row.siblings), "sibling accounting")
        return columns


def fields(data, length):
    check(len(data) == 48 * length, "wrong field byte count")
    values = list(E.iter_unpack(data))
    check(all(max(x) < P for x in values), "noncanonical field encoding")
    return values


def factor(z, w):
    # Equality evaluation at a non-Boolean coordinate.
    return add(add(ONE, scale(add(z, w), -1)), scale(mul(z, w), 2))


def evaluate(stage, table, outer, points, ids):
    """Evaluate the terminal table tensored with the later row weights.

    This works backwards from the table, independently of Rust's forward
    residual update. Each high bit contributes one linear factor.
    """
    size = len(table)
    low = size.bit_length()-1
    check(stage.k == size << len(outer), "wrong residual dimension")
    values = []
    for z in points:
        value = dot(table, equality(z[:low]))
        for x, w in zip(z[low:], outer, strict=True):
            value = mul(value, factor(x, w))
        values.append(value)

    def orbit(j):
        x = pow(stage.root, j % stage.n, P)
        # The orbit coordinate is a base-field scalar.
        value = ZERO
        for coeff in reversed(table):
            value = add(coeff, scale(value, x))
        power = pow(x, size, P)
        for w in outer:
            value = mul(value, add(ONE, scale(w, power-1)))
            power = power * power % P
        return value

    for j in ids:
        y = orbit(j)
        for t in range(stage.width-1):
            pos = j*(stage.width-1) + t
            weight = int.from_bytes(stage.weights[8*pos:8*pos+8], "little")
            y = add(y, scale(orbit(j+1+t), weight))
        values.append(y)
    return values


def residual(weights, table, history):
    # The terminal low bits precede the fold bits in reverse stage order.
    outer = []
    terms = []
    for stage, pts, ids, beta, gamma in reversed(history):
        outer.extend(gamma)
        terms.append((beta[0], dot(beta[1:], evaluate(stage, table, outer, pts, ids))))
    size = len(table)
    check(len(weights) == size << len(outer), "initial residual dimension")
    partial = [dot(weights[j:j+size], table) for j in range(0, len(weights), size)]
    value = dot(equality(outer), partial)
    for coeff, term in reversed(terms):
        value = add(mul(coeff, value), term)
    return value


@dataclass
class Report:
    hashes: int
    draws: int
    frames: list
    proof_bytes: int
    merkle: list
    setup_bytes: int


def replay(data, geometry, rotation, chunked, expected_weights=None):
    tape = Tape(data)
    check(tape.take(10) == b"PRSLOG01" + bytes([rotation, chunked]), "wrong receipt header")
    setup, tape.state = tape.hashed()
    stages = parse_setup(setup, geometry)
    if expected_weights is not None:
        source = Reader(expected_weights)
        for stage in stages:
            check(stage.weights == source.take(len(stage.weights)), "wrong public weight slice")
        source.finish()
    check(tape.take(1) == b"P", "missing proof")
    length = tape.number()
    roots, rounds, table = proof(tape.take(length))
    first = stages[0]
    check(len(roots)+1 == len(rounds) == len(stages), "inconsistent stage counts")
    check(len(table) == stages[-1].k, "terminal table length")
    root, weights = tape.statement(first.k, chunked)
    targets = fields(tape.frame(2), first.rows)
    points = tape.points(first)
    tape.frame(6, encoded(rounds[0].answers))
    check(not rounds[0].polys, "unexpected first-stage polynomial")
    rows = equality(tape.draw(7, first.depth))
    value = dot(rows, targets)
    history, merkle = [], []
    for i, (stage, row) in enumerate(zip(stages, rounds, strict=True)):
        last = i+1 == len(stages)
        if last:
            tape.frame(12, encoded(table))
        else:
            child, reply = stages[i+1], rounds[i+1]
            tape.frame(8, roots[i])
            next_points = tape.points(child)
            tape.frame(6, encoded(reply.answers))

        ids = sorted({x & (stage.n-1) for x in tape.draw(4, stage.draws)})
        before = tape.hashes
        cols = tape.authenticate(stage, row, ids, root, i == 0)
        merkle.append((len(ids), len(row.siblings), tape.hashes-before))
        check(len(row.answers) == stage.rows * stage.samples, "wrong answer count")
        claims = [dot(rows, row.answers[j:j+stage.rows])
                  for j in range(0, len(row.answers), stage.rows)]
        claims.extend(dot(rows, col) for col in cols)
        if last:
            check(claims == evaluate(stage, table, [], points, ids), "terminal sample/column test")
            check(value == residual(weights, table, history), "residual dot product")
            break

        tape.frame(9, encoded(claims))
        beta = tape.draw(5, 1+len(claims))
        value = dot(beta, [value] + claims)
        gamma = []
        check(len(reply.polys) == child.depth, "wrong sumcheck length")
        for const, quad in reply.polys:
            tape.frame(10, encoded((const, quad)))
            z, = tape.draw(11, 1)
            gamma.append(z)
            linear = add(add(value, scale(const, -2)), scale(quad, -1))
            value = add(const, mul(z, add(linear, mul(z, quad))))
        history.append((stage, points, ids, beta, gamma))
        rows = equality(gamma)
        root, points = roots[i], next_points

    check(tape.take(1) == b"Z", "missing verifier completion")
    tape.finish()
    check(len(set(tape.names)) == len(tape.names), "duplicate challenge address")
    return Report(tape.hashes, len(tape.names), tape.frames, length, merkle, len(setup))
