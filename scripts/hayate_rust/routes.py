"""Generate untrusted forward masks for the four PCS specializations."""


def forward_mask(edges, guards, lifted, matches):
    want = 6 if lifted else 8
    blocked = set()
    for src, dst, value, positive, tags in guards:
        def allows():
            if value == ("arg", 5):
                if not matches:
                    return not positive or any(t != want for t in tags)
                tag = want
            elif value == ("field", 7, ("arg", 0)):
                tag = int(lifted)
            elif value == ("field", 6, ("arg", 0)):
                tag = 0
            elif value == ("field", 8, ("arg", 0)):
                tag = 1
            else:
                return True
            return (tag in tags) == positive
        if not allows():
            blocked.add((src, dst))
    return reachable(edges, blocked)


def reachable(edges, blocked):
    seen = {1}
    while True:
        found = {j for i, op, j in edges if i in seen and (i, j) not in blocked}
        if found <= seen:
            return sum(1 << i for i in seen)
        seen.update(found)


def dispatch_masks(edges, guards):
    yield "def reachable : Bool → Bool → Nat"
    for lifted in (True, False):
        for matches in (True, False):
            word = forward_mask(edges, guards, lifted, matches)
            yield f"  | {str(lifted).lower()}, {str(matches).lower()} => 0x{word:x}"


def fast_masks(edges, guards):
    """Reachable vertices when BEEP is disabled."""
    yield "def reachable : Bool → Nat"
    for empty in (False, True):
        blocked = set()
        for src, dst, v, pos, tags in guards:
            if v == ("arg", 6) and ((0 in tags) != pos):
                blocked.add((src, dst))
            if v == ("length", ("arg", 2)) and tags == [0] and empty != pos:
                blocked.add((src, dst))
        word = reachable(edges, blocked)
        yield f"  | {str(empty).lower()} => 0x{word:x}"
