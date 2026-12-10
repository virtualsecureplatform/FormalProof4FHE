"""Check the public artifacts emitted by the pinned native fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROFILE = json.loads((HERE / "profile.json").read_text())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()



def opening_fields(lean, replay, meters):
    allowances = {}
    for line in lean:
        if line.startswith("HB_OPENING_ALLOWANCE "):
            _, size, maximum = line.split()
            size, maximum = int(size), int(maximum)
            require(0 < size <= maximum and size not in allowances, "invalid calibrated opening allowance")
            allowances[size] = maximum
    require(len(allowances) == 4, "missing calibrated opening dimensions")
    groups = {case: {"single": {}, "batch": {}} for case in meters}
    for line in replay:
        if not line.startswith("HB_OPENING_FIELDS "):
            continue
        _, case, kind, size, readers, draws, maximum = line.split()
        size, readers, draws, maximum = map(int, (size, readers, draws, maximum))
        require(case in groups and kind in groups[case] and size in allowances, "unknown opening field descriptor")
        group = groups[case][kind]
        require(str(size) not in group and readers > 0, "invalid opening field group")
        require(size <= maximum <= allowances[size], "opening reader exceeded the Lean allowance")
        require((readers-1)*size+maximum <= draws <= readers*maximum, "inconsistent opening draws")
        group[str(size)] = {"readers": readers, "draws": draws, "max_draws": maximum}
    for case, kinds in groups.items():
        entries = [entry for kind in kinds.values() for entry in kind.values()]
        require(sum(entry["readers"] for entry in entries) <= meters[case]["readers"], "too many opening readers")
        require(sum(entry["readers"]+entry["draws"] for entry in entries) <= meters[case]["observations"],
                "too many opening observations")
    require(all(groups["archived"].values()), "archived verification must reach both opening kinds")
    require(not any(groups["altered"].values()), "altered output unexpectedly reached opening fields")
    return groups

def ntt_sampling(lean, replay, request_bytes):
    layouts = [line.split()[1:] for line in lean if line.startswith("HB_NTT_LAYOUT ")]
    require(len(layouts) == 1, "expected one Lean NTT layout")
    rows, width, rounds, row_limit, compression_limit = map(int, layouts[0])
    meters = [line.split()[1:] for line in replay if line.startswith("HB_NTT_SAMPLING ")]
    require(len(meters) == 1 and meters[0][0] == "archived", "unexpected first-transform coverage")
    parent, bound, folded_frame, observations, volume = map(int, meters[0][1:])
    require(0 < parent <= 2*request_bytes + 410215, "NTT handoff exceeds the proved size bound")
    require(parent < bound <= parent+350 and folded_frame >= 46, "invalid transform framing")
    phases = [line.split()[1:] for line in replay if line.startswith("HB_NTT_PHASE ")]
    require(len(phases) == rounds+1, "wrong number of NTT field phases")
    transcript = bound
    counted = measured = 0
    recorded = []
    for i, (case, index, size, key, receipt, draws) in enumerate(phases):
        index, size, key, receipt, draws = map(int, (index, size, key, receipt, draws))
        require(case == "archived" and index == i, "out-of-order NTT phase")
        if i == 1:
            transcript += folded_frame
        label = b"packed NTT atomic row points v2" if i == 0 else b"packed NTT coefficient compression"
        require(size == (rows if i == 0 else width), "unexpected NTT field dimension")
        require(size <= draws <= (row_limit if i == 0 else compression_limit), "NTT draw count outside the allowance")
        require(key == transcript+131+len(label), "NTT field key length mismatch")
        require(receipt == 34+8*draws, "NTT receipt omitted consumed bytes")
        counted += draws+3
        measured += (draws+1)*(1+key)+2*(1+receipt)
        transcript += 228+2*len(label)
        recorded.append({"requested": size, "key_bytes": key, "receipt_input_bytes": receipt, "draws": draws})
    require((counted, measured) == (observations, volume), "NTT observed count or volume mismatch")
    folded = folded_frame - 46
    require(folded <= request_bytes, "folded polynomial tables exceed the request")
    require(counted + 2 <= 188 and measured <= 58*(parent+513)+982+8*(16*(parent+folded+3220)+310),
            "first NTT field sampler exceeds its proved allowance")
    return {"parent_bytes": parent, "bound_bytes": bound, "folded_frame_bytes": folded_frame,
            "observations": observations, "oracle_volume": volume, "phases": recorded}


def ntt_stage(lean, replay, request_bytes, first_sampler, meter):
    stages = [line.split()[1:] for line in replay if line.startswith("HB_NTT_STAGE ")]
    require(len(stages) == 1 and stages[0][0] == "archived", "unexpected transform stage coverage")
    children, compressions, batches, indices, readers, count, volume, parent = map(int, stages[0][1:])
    phases = first_sampler["phases"]
    require(children == 17 and compressions == children*(len(phases)-1), "wrong transform or compression count")
    require(batches == indices == 2*children, "each child must finish its two batch openings")
    fields = children + compressions + batches
    require(readers == 2*fields + indices, "incomplete transform field, receipt or index readers")
    matrices = [line.split()[1:] for line in lean if line.startswith("HB_NTT_BATCH ")]
    require(len(matrices) == 1, "expected one Lean transform batch dimension")
    require("HB_OPENING_ALLOWANCE " + " ".join(matrices[0]) in lean, "transform batch dimension differs from the prepared role")
    layouts = next(line for line in lean if line.startswith("HB_NTT_LAYOUT ")).split()
    batch_size, batch_limit = map(int, matrices[0])
    row_size, width, _, row_limit, compression_limit = map(int, layouts[1:])
    overhead = 3*fields + 2*indices
    minimal = overhead + children*row_size + compressions*width + batches*batch_size
    maximal = overhead + children*row_limit + compressions*compression_limit + batches*batch_limit
    require(minimal <= count <= maximal, "transform draw count outside the calibrated range")
    require(readers <= meter["readers"] and count <= min(meter["observations"], 5*request_bytes+3672),
            "transform count exceeds the service meter or proved allowance")
    require(first_sampler["oracle_volume"] <= volume <= min(meter["oracle_volume"],
            340000*(3*request_bytes+1569753)+5*request_bytes), "transform volume outside the proved allowance")
    require(first_sampler["bound_bytes"] < parent <= 3*request_bytes+1479753, "invalid returned transform parent")
    return {"children": children, "compressions": compressions, "batches": batches, "index_readers": indices,
            "readers": readers, "observations": count, "oracle_volume": volume, "returned_parent_bytes": parent}


def radix_linear(lean, replay, request_bytes, transforms, meter):
    layouts = [line.split()[1:] for line in lean if line.startswith("HB_RADIX_LAYOUT ")]
    stages = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_LINEAR ")]
    proofs = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_PROOF ")]
    require(len(layouts) == len(stages) == len(proofs) == 1 and stages[0][0] == "archived",
            "expected one archived radix linear stage and one calibrated layout")
    digits, width, arity, sources, limit = map(int, layouts[0])
    (start, shared, bound, assembly, linear, opening, challenges, openings, indices,
     sampler_count, sampler_volume, count, volume, returned) = map(int, stages[0][1:])
    proof_bytes, = map(int, proofs[0])
    require(0 < proof_bytes <= request_bytes, "linear proof exceeds the packet")
    require(start == transforms["returned_parent_bytes"], "radix parent differs from the preceding handoff")
    require(shared == start + 17 + len(b"packed canonical shared radix decomposition v1")
            and shared < bound <= start+1482 and bound < assembly <= start+2128
            and assembly < linear <= assembly+5912, "radix binding or assembly exceeds its frame bound")
    require(width == 4 and challenges == arity and openings == indices == sources == 2*digits+2,
            "radix linear challenge or opening count mismatch")
    require(opening == linear+300*challenges and opening < returned <= start+proof_bytes+215646,
            "radix transcript growth exceeds its bound")
    require((width+3)*challenges <= sampler_count <= (limit+3)*challenges,
            "radix linear draws outside the calibrated range")
    label = b"packed linear independent challenges"
    minimum_volume = sum((width+1)*(1+linear+300*i+131+len(label))+2*(1+34+8*width)
                         for i in range(challenges))
    require(minimum_volume <= sampler_volume <= challenges*(16*(linear+300*challenges+168)+310),
            "radix linear sampler volume outside the calibrated range")
    if sampler_count == (width+3)*challenges:
        require(sampler_volume == minimum_volume, "first-draw radix linear sampler volume mismatch")
    matrices = [line.split()[1:] for line in lean if line.startswith("HB_NTT_BATCH ")]
    matrix_size, matrix_limit = map(int, matrices[0])
    require(sampler_count+openings*(matrix_size+5) <= count <= sampler_count+openings*(matrix_limit+5),
            "radix opening observations outside the calibrated range")
    require(count <= min(meter["observations"], 5*proof_bytes+585) and
            sampler_volume <= volume <= min(meter["oracle_volume"], 180000*(start+proof_bytes+216129)+5*proof_bytes),
            "radix linear cost exceeds its service meter or proved allowance")
    return {"linear_proof_bytes": proof_bytes, "parent_bytes": start, "shared_parent_bytes": shared,
            "radix_bound_bytes": bound, "assembled_bytes": assembly, "linear_bound_bytes": linear,
            "opening_parent_bytes": opening, "challenges": challenges, "openings": openings,
            "index_readers": indices, "sampler_observations": sampler_count, "sampler_volume": sampler_volume,
            "observations": count, "oracle_volume": volume, "returned_parent_bytes": returned}


def comparison_prepare(lean, replay, first):
    records = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_LOOKUP ")]
    require(len(records) == 1 and records[0][0] == "archived", "unexpected comparison lookup coverage")
    requests, bindings, registry_start, prepared = map(int, records[0][1:])
    layout = next(line for line in lean if line.startswith("HB_RADIX_LAYOUT ")).split()
    digits, _, _, sources, _ = map(int, layout[1:])
    start = first["returned_parent_bytes"]
    request_bytes = requests-start-17-len(b"canonical shared-query extension lookups v1")
    registry_bytes = prepared-registry_start-17-len(b"packed deferred opening registry v1")
    require(bindings == digits and 0 < request_bytes <= 25089, "invalid comparison request vector")
    require(requests < registry_start <= requests+bindings*(3099+256+128*3),
            "comparison binding frames exceed the calibrated size bound")
    require(registry_bytes == 1+128*(sources-1), "comparison registry differs from the original source count")
    require(prepared <= start+57433, "comparison preparation exceeds the proved transcript bound")
    return {"request_vector_bytes": request_bytes, "bindings": bindings,
            "bound_parent_bytes": registry_start, "registry_payload_bytes": registry_bytes,
            "prepared_parent_bytes": prepared}


def transcript_frame_bytes(label, payload):
    return 17 + len(label) + payload


def lookup_fork(replay, first, prepared):
    records = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_FORK ")]
    require(len(records) == 1 and records[0][0] == "archived", "unexpected lookup fork coverage")
    grouped, flat, retained, child, observations, volume = map(int, records[0][1:])
    groups = prepared["bindings"]
    require(groups == 8 and grouped == flat + 1 + 3*groups - 3 and 3+512*groups <= flat
            and grouped <= 36945, "invalid canonical eight-table multiplicity encoding")

    frame = transcript_frame_bytes

    seed = prepared["prepared_parent_bytes"] + frame(b"shared lookup grouped multiplicities", grouped)
    seed += frame(b"extension lookup multiplicities", flat)
    seed += frame(b"classical extension lookup child v1", len(b"packed extension tuple lookup"))
    seed += frame(b"classical child seed", 8)
    require(retained == seed + frame(b"classical child seed", 64)
            and retained <= first["returned_parent_bytes"] + 132457, "invalid retained lookup parent")
    checkpoint = retained + frame(b"parent checkpoint", 0)
    identity = child - frame(b"typed extension identity", 80)
    require(0 < identity and child <= 2048 and observations == 7, "invalid initialized child")
    require(volume == 2*(1+seed) + 2*(1+checkpoint) + (1+identity)
            + 2*(1+len(b"HasteBoots consumed field bytes v1")), "lookup fork meter differs from framing")
    require(volume + 25137 <= 4*first["returned_parent_bytes"] + 559068, "lookup fork exceeds Lean bound")
    return {"grouped_bytes": grouped, "flattened_bytes": flat, "retained_parent_bytes": retained,
            "initialized_child_bytes": child, "observations": observations, "oracle_volume": volume}


def extension_field_meter(parent, label, degree, draws):
    frame = transcript_frame_bytes
    key = parent + frame(b"typed request kind", 6) + frame(b"field challenge kind", len(b"extension vector"))
    key += frame(b"extension basis", 8+16*degree**3) + frame(label, 24)
    volume = (1+draws)*(1+key) + 2*(1+len(b"HasteBoots consumed field bytes v1")+8*draws)
    return key + frame(label, 80), volume


def collector_frames(parent, hashes, points, degree, size):
    frame = transcript_frame_bytes
    measured = 0

    def field(label, draws):
        nonlocal parent, measured
        parent, volume = extension_field_meter(parent, label, degree, draws)
        measured += volume

    for _ in range(hashes):
        parent += frame(b"shared lookup challenge request", 1)
        field(b"extension tuple hash challenge", degree)
        field(b"extension tuple reciprocal challenge", degree)
    parent += frame(b"shared lookup helper roots", 1+64*points)
    for _ in range(points):
        field(b"shared lookup equality point", size)
    return measured, parent


def lookup_collector(replay, first, fork):
    records = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_COLLECTOR ")]
    require(len(records) == 1 and records[0][0] == "archived", "unexpected lookup collector coverage")
    hashes, offsets, points, hdraws, odraws, edraws, size, observations, volume, child = map(int, records[0][1:])
    descriptor = PROFILE["descriptor"]
    degree = descriptor["extension_degree"]
    require(hashes == points == 8 and offsets >= hashes and size == degree*descriptor["role_variables"][1],
            "invalid lookup sampling schedule")
    require(hdraws >= hashes*degree and odraws >= offsets*degree and edraws >= points*size,
            "incomplete lookup field samples")
    require(observations == hdraws+odraws+edraws+3*(hashes+offsets+points),
            "lookup observation count differs from the field and receipt readers")
    # The pinned fixture had no rejected candidates or reciprocal poles. This
    # fixes the draw count of every reader, so its cost can be recomputed.
    require((offsets, hdraws, odraws, edraws) == (hashes, hashes*degree, offsets*degree, points*size),
            "unexpected retry in pinned lookup trace")
    measured, parent = collector_frames(fork["initialized_child_bytes"], hashes, points, degree, size)
    require((measured, parent) == (volume, child), "lookup collector meter differs from reconstructed readers")
    # One request and one sample start per job, one tick per candidate, then ready [].
    batch_ticks = 2*hashes + hdraws + odraws + 1
    equality_ticks = points + edraws
    allowance = 4*batch_ticks + 3*equality_ticks
    require(fork["initialized_child_bytes"] < child <= 2048 + 1470*batch_ticks + 564 + 760*equality_ticks,
            "unexpected equality transcript length")
    require(0 < volume and observations <= allowance
            and volume <= allowance*(4096+1470*batch_ticks+760*equality_ticks),
            "lookup collector exceeds Lean budget")
    require(fork["oracle_volume"] + 25137 + volume <= 4*first["returned_parent_bytes"] + 559068
            + allowance*(4096+1470*batch_ticks+760*equality_ticks), "registered lookup exceeds Lean budget")
    return {"compression_fields": hashes, "reciprocal_fields": offsets, "equality_fields": points,
            "compression_draws": hdraws, "reciprocal_draws": odraws, "equality_draws": edraws,
            "words_per_equality_point": size, "lookup_ticks": batch_ticks, "equality_ticks": equality_ticks,
            "observations": observations, "oracle_volume": volume, "returned_child_bytes": child}


def lookup_body(replay, radix, fork, collector):
    records = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_BODY ")]
    require(len(records) == 1 and records[0][0] == "archived", "unexpected lookup body coverage")
    statement, returned, count, volume, terminal, close_count, close_volume, parent = map(int, records[0][1:])
    rounds = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_ROUND ")]
    descriptor = PROFILE["descriptor"]
    degree = descriptor["extension_degree"]
    require(len(rounds) == descriptor["role_variables"][1], "incomplete scalar round trace")
    require(0 < statement <= 754 and 0 < terminal <= 1007, "unchecked statement or terminal frame size")
    frame = transcript_frame_bytes
    child = collector["returned_child_bytes"] + frame(b"independent scalar sumcheck batch v1", statement)
    measured = observations = 0
    packets = []
    for i, (case, index, packet, draws) in enumerate(rounds):
        index, packet, draws = map(int, (index, packet, draws))
        require(case == "archived" and index == i and 0 < packet <= 2402 and draws >= degree,
                "invalid lookup scalar round")
        child += frame(b"scalar batch round messages", packet)
        child, price = extension_field_meter(child, b"scalar batch common challenge", degree, draws)
        measured += price
        observations += draws+3
        packets.append({"packet_bytes": packet, "draws": draws})
    require((child, observations, measured) == (returned, count, volume), "scalar log differs from the native framing")
    ticks = len(rounds) + sum(row["draws"] for row in packets) + 1
    start = radix["returned_parent_bytes"]
    key = 4096+1470*collector["lookup_ticks"]+760*collector["equality_ticks"]+4096*ticks
    require(returned <= key and count <= 3*ticks and volume <= 3*ticks*(key+1), "scalar verifier exceeds Lean bound")
    checkpoint = fork["retained_parent_bytes"] + frame(b"parent checkpoint", 0)
    fingerprint = returned + frame(b"shared lookup terminal values", terminal) + frame(b"classical child finish", 8)
    require(close_count == 4 and close_volume == 2*(checkpoint+1)+2*(fingerprint+1), "lookup close meter mismatch")
    require(parent == fork["retained_parent_bytes"] + frame(b"classical extension lookup child v1", 64)
            and parent <= start+132573, "lookup fingerprint missing from the helper opening")
    require(volume+close_volume <= 3*ticks*(key+2)+2*start+2*key+267300, "lookup body exceeds Lean bound")
    return {"statement_bytes": statement, "rounds": packets, "scalar_ticks": ticks,
            "scalar_observations": count, "scalar_oracle_volume": volume, "scalar_transcript_bytes": returned,
            "terminal_payload_bytes": terminal, "close_observations": close_count, "close_oracle_volume": close_volume,
            "first_helper_parent_bytes": parent}


def opening_calibration(lean, role):
    descriptor = PROFILE["descriptor"]
    size = 2**descriptor["role_left_vars"][role] * descriptor["role_widths"][role]**2
    columns = descriptor["role_queries"][role]
    allowances = [int(line.split()[2]) for line in lean if line.startswith(f"HB_OPENING_ALLOWANCE {size} ")]
    require(len(allowances) == 1 and columns == 544, "invalid opening calibration")
    return size, allowances[0], columns


def comparison_opening_meter(parent, encoded, proof_bytes, calibration, field_overhead, growth):
    field, draws, indices, returned, observations, work = map(int, encoded)
    size, allowance, columns = calibration
    require(proof_bytes > 0 and size <= draws <= allowance and observations == draws+5, "invalid opening price or draws")
    require(parent < field <= parent+field_overhead and field < indices, "invalid field or column reader")
    receipt = len(b"HasteBoots consumed field bytes v1") + 8*draws
    require(work == (draws+1)*(1+field) + 2*(1+receipt) + 2*(1+indices), "opening reader volume mismatch")
    require(returned == indices + transcript_frame_bytes(b"mw atomic column block v5", 8*columns)
            and returned <= parent+proof_bytes+growth, "invalid opening parent growth")
    require(observations <= 5*proof_bytes+14 and work <= 9844*(parent+field_overhead)+5*proof_bytes,
            "opening exceeds Lean allowance")
    return {"proof_bytes": proof_bytes, "field_key_bytes": field, "draws": draws, "column_key_bytes": indices,
            "returned_parent_bytes": returned, "observations": observations, "oracle_volume": work}


def lookup_helpers(lean, replay, request_bytes, radix, fork, collector, body, first_half):
    openings = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_HELPER ")]
    sizes = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_HELPER_PROOF ")]
    require(len(openings) == len(sizes) == 8, "incomplete helper openings")
    calibration = opening_calibration(lean, 1)
    parent = body["first_helper_parent_bytes"]
    total_bytes = count = volume = 0
    rows = []
    for i, (opening, proof) in enumerate(zip(openings, sizes)):
        case, index, *encoded = opening
        proof_index, proof_bytes = map(int, proof)
        require(case == "archived" and int(index) == proof_index == i, "out-of-order helper opening")
        row = comparison_opening_meter(parent, encoded, proof_bytes, calibration, 6858+433, 12000)
        parent = row["returned_parent_bytes"]
        total_bytes += proof_bytes
        count += row["observations"]
        volume += row["oracle_volume"]
        rows.append(row)
    limit = radix["returned_parent_bytes"] + total_bytes + 228573
    require(total_bytes <= request_bytes and parent <= limit
            and count <= 5*total_bytes+112 and volume <= 78752*limit+5*total_bytes,
            "helper loop exceeds packet or transcript allowance")
    prefix_count = 49 + fork["observations"] + collector["observations"] + body["scalar_observations"] + body["close_observations"]
    prefix_volume = 25137 + fork["oracle_volume"] + collector["oracle_volume"] + body["scalar_oracle_volume"] + body["close_oracle_volume"]
    require(prefix_count <= 30268 and prefix_volume <= 1710000*(1+request_bytes),
            "registered body exceeds its short-run allowance")
    if first_half:
        require(limit <= 5*request_bytes+1923972 and prefix_count+count <= 7*(1+request_bytes)
                and prefix_volume+volume <= 3200000*(1+request_bytes), "first helper prefix exceeds its packet allowance")
    return {"openings": rows, "proof_bytes": total_bytes, "observations": count,
            "oracle_volume": volume, "returned_parent_bytes": parent}


def lookup_batches(lean, replay, request_bytes, radix, fork, collector, body, helpers, meter, first_half):
    seals = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_SEAL ")]
    opens = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_BATCH ")]
    sizes = [line.split()[1:] for line in replay if line.startswith("HB_LOOKUP_BATCH_PROOF ")]
    require(len(seals) == 1 and seals[0][0] == "archived", "missing comparison seal")
    groups, claim_bytes, sealed = map(int, seals[0][1:])
    require(0 < groups == len(opens) == len(sizes) <= 17, "missing used source group")
    helper_parent = helpers["returned_parent_bytes"]
    require(0 < claim_bytes <= groups*32768 and
            sealed == helper_parent+claim_bytes+transcript_frame_bytes(b"packed deferred opening seal v1", 2),
            "source claim or seal framing mismatch")
    parent = sealed
    rows = []
    previous_owner = -1
    slots = set()
    calibration = opening_calibration(lean, 0)
    for i, (opening, proof) in enumerate(zip(opens, sizes)):
        case, index, slot, owner, *encoded = opening
        index, slot, owner = map(int, (index, slot, owner))
        proof_index, proof_bytes = map(int, proof)
        require(case == "archived" and index == proof_index == i and previous_owner < owner <= slot < 17 and slot not in slots,
                "invalid deferred source ownership or order")
        previous_owner = owner
        slots.add(slot)
        row = comparison_opening_meter(parent, encoded, proof_bytes, calibration, 25291, 29930)
        parent = row["returned_parent_bytes"]
        rows.append(dict(slot=slot, owner=owner, **row))
    proof_bytes = sum(row["proof_bytes"] for row in rows)
    count = sum(row["observations"] for row in rows)
    volume = sum(row["oracle_volume"] for row in rows)
    limit = helper_parent+proof_bytes+1065994
    require(parent <= limit and count <= 5*proof_bytes+238 and volume <= 167348*(limit+25291)+5*proof_bytes,
            "deferred loop exceeds Lean allowance")
    opening_bytes = proof_bytes + helpers["proof_bytes"]
    require(radix["linear_proof_bytes"] + opening_bytes <= request_bytes, "duplicate or missing radix packet charge")
    total_count = fork["observations"]+collector["observations"]+body["scalar_observations"]+body["close_observations"]+helpers["observations"]+count
    total_volume = fork["oracle_volume"]+collector["oracle_volume"]+body["scalar_oracle_volume"]+body["close_oracle_volume"]+helpers["oracle_volume"]+volume
    # Native transcript events cover SHAKE. Add the proved SHA-512 context maxima when comparing to Lean.
    comparison_limit = radix["returned_parent_bytes"]+opening_bytes+1294567
    core_count = total_count-count-helpers["observations"]+49
    core_volume = total_volume-volume-helpers["oracle_volume"]+25137
    require(parent <= comparison_limit and total_count+49+17 <= core_count+5*opening_bytes+367 and
            total_volume+25137+8721 <= core_volume+246100*(comparison_limit+25291)+5*opening_bytes+8721,
            "comparison exceeds its parent and opening allowance")
    if first_half:
        require(parent <= 5*request_bytes+2989966 and total_count+49+17 <= request_bytes//2+5*opening_bytes+367 and
                total_volume+25137+8721 <= 8400000*(1+request_bytes), "first comparison exceeds packet allowance")
    require(total_count+radix["observations"] <= meter["observations"] and total_volume+radix["oracle_volume"] <= meter["oracle_volume"],
            "comparison exceeds full native meter")
    return {"groups": groups, "claim_frame_bytes": claim_bytes, "sealed_parent_bytes": sealed, "openings": rows,
            "proof_bytes": proof_bytes, "observations": count, "oracle_volume": volume, "returned_parent_bytes": parent,
            "comparison_shake_observations": total_count, "comparison_shake_volume": total_volume}


def radix_half_record(lean, replay, request_bytes, predecessor, meter, *, first_half):
    linear = radix_linear(lean, replay, request_bytes, predecessor, meter)
    preparation = comparison_prepare(lean, replay, linear)
    fork = lookup_fork(replay, linear, preparation)
    collector = lookup_collector(replay, linear, fork)
    body = lookup_body(replay, linear, fork, collector)
    helpers = lookup_helpers(lean, replay, request_bytes, linear, fork, collector, body, first_half)
    batches = lookup_batches(lean, replay, request_bytes, linear, fork, collector, body, helpers, meter, first_half)
    sizes = [int(line.split()[1]) for line in replay if line.startswith("HB_RADIX_ENCODED ")]
    component_bytes = linear["linear_proof_bytes"]+helpers["proof_bytes"]+batches["proof_bytes"]
    require(len(sizes) == 1 and component_bytes <= sizes[0] <= request_bytes, "radix components exceed their encoded half")
    return {"linear": linear, "preparation": preparation, "fork": fork, "collector": collector, "body": body,
            "helpers": helpers, "batches": batches, "proof_bytes": sizes[0]}


def radix_pair_record(first, second, replay, request_bytes, meter, proof_bytes):
    halves = (first, second)
    pairs = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_PAIR ")]
    require(len(pairs) == 1 and pairs[0][0] == "archived", "missing archived two-half interval")
    count, volume = map(int, pairs[0][1:])
    require(count == sum(half["linear"]["observations"]+half["batches"]["comparison_shake_observations"] for half in halves)
            and volume == sum(half["linear"]["oracle_volume"]+half["batches"]["comparison_shake_volume"] for half in halves),
            "radix measurements differ from the complete interval before the accumulator")
    body_count = sum(h["fork"]["observations"]+h["collector"]["observations"]+h["body"]["scalar_observations"]+
                     h["body"]["close_observations"] for h in halves)
    body_volume = sum(h["fork"]["oracle_volume"]+h["collector"]["oracle_volume"]+h["body"]["scalar_oracle_volume"]+
                      h["body"]["close_oracle_volume"] for h in halves)
    # Both registered bodies can also hash the eight request contexts and source registry.
    require(body_count+2*49 <= request_bytes//2 and body_volume+2*25137 <= 3420000*(1+request_bytes),
            "registered radix bodies exceed the joint allowance")
    encoded = sum(half["proof_bytes"] for half in halves)
    parent = second["batches"]["returned_parent_bytes"]
    cap = 3*request_bytes+encoded+4500179
    require(encoded <= request_bytes and parent <= cap, "combined radix size exceeds its packet bound")
    require(count <= min(meter["observations"], body_count+5*encoded+1904) and
            volume <= min(meter["oracle_volume"], body_volume+852200*(cap+25291)+5*encoded),
            "two-half SHAKE work exceeds the service meter or the radix allowance")
    rejects = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_REJECT ")]
    changes = [line.split()[1:] for line in replay if line.startswith("HB_RADIX_CHANGED_BYTE ")]
    require(len(rejects) == len(changes) == 1 and rejects[0][0] == "changed-source", "missing late source rejection")
    groups, readers, rejected_count, rejected_volume, pair_count, pair_volume = map(int, rejects[0][1:])
    offset, old, new = map(int, changes[0])
    require(0 <= offset < proof_bytes and 0 <= old < 256 and new == old^1, "invalid proof bit change")
    require(groups == second["batches"]["groups"] and (pair_count, pair_volume) == (count, volume),
            "rejected packet did not reach the last source column in the second radix half")
    require(0 < readers < meter["readers"] and pair_count < rejected_count < meter["observations"]
            and pair_volume < rejected_volume < meter["oracle_volume"], "invalid late rejection meter")
    require(rejected_count <= 16*(1+request_bytes) and rejected_volume <= 112000000*(1+request_bytes),
            "late rejection exceeded the whole-packet allowance")
    return {"proof_bytes": encoded, "registered_shake_observations": body_count,
            "registered_shake_volume": body_volume, "observations": count, "oracle_volume": volume,
            "accumulator_parent_bytes": parent,
            "rejected_final_source": {"proof_byte_offset": offset, "original_byte": old, "changed_byte": new,
                                      "readers": readers, "observations": rejected_count, "oracle_volume": rejected_volume}}


def accumulator_record(lean, replay, request_bytes, proof_bytes, radix, meter):
    def records(label):
        return [line.split()[1:] for line in replay if line.startswith("HB_ACCUMULATOR" + label + " ")]
    stage, totals, lanes, batches, proofs = (records(k) for k in ("", "_TOTAL", "_LANE", "_BATCH", "_PROOF"))
    require(len(stage) == len(totals) == 1 and stage[0][0] == totals[0][0] == "archived", "missing accumulator interval")
    start, bound, returned = map(int, stage[0][1:])
    require(start == radix["accumulator_parent_bytes"] and start < bound <= start+37870, "accumulator binding handoff mismatch")
    layouts = [line.split()[1:] for line in lean if line.startswith("HB_ACCUMULATOR_LAYOUT ")]
    require(len(layouts) == 1, "missing calibrated accumulator geometry")
    polynomial, rounds, padded, row_variables, arity, width = map(int, layouts[0])
    require((polynomial, rounds, padded, 2**row_variables, arity, width) == (1024, 728, 1024, 1024, 19, 4),
            "accumulator geometry differs from checked setup")
    require(len(lanes) == arity and len(batches) == len(proofs) == 7, "incomplete accumulator trace")
    parent = bound
    lane_count = lane_volume = 0
    lane_rows = []
    for i, (case, index, *encoded) in enumerate(lanes):
        field, draws, after, count, volume = map(int, encoded)
        require(case == "archived" and int(index) == i and 4 <= draws <= 13, "invalid accumulator lane")
        require(field == parent+170 and after == parent+306 and count == draws+3, "accumulator lane key or receipt mismatch")
        require(volume == (draws+1)*(field+1)+2*(35+8*draws), "accumulator lane volume mismatch")
        lane_rows.append({"field_key_bytes": field, "draws": draws, "returned_parent_bytes": after})
        parent = after
        lane_count += count
        lane_volume += volume
    require(lane_count <= 19*16 and lane_volume <= 19*(16*(bound+19*306+171)+310), "accumulator sampler exceeds allowance")
    calibration = opening_calibration(lean, 0)
    families = (row_variables+3, 1, 3, 2, 1, 1, 1)
    rows = []
    for i, (batch, proof) in enumerate(zip(batches, proofs)):
        case, index, queries, *encoded = batch
        proof_index, count, size = map(int, proof)
        require(case == "archived" and int(index) == proof_index == i and int(queries) == count == families[i],
                "accumulator source order or query count mismatch")
        row = comparison_opening_meter(parent, encoded, size, calibration, 6210*count+451, 6210*count+738+8*calibration[2])
        rows.append(dict(queries=count, **row))
        parent = row["returned_parent_bytes"]
    batch_bytes = sum(row["proof_bytes"] for row in rows)
    count = lane_count + sum(row["observations"] for row in rows)
    volume = lane_volume + sum(row["oracle_volume"] for row in rows)
    require(radix["proof_bytes"]+batch_bytes <= request_bytes, "radix and accumulator bytes exceed packet")
    require((count, volume) == tuple(map(int, totals[0][1:])), "accumulator stages differ from continuous SHAKE meter")
    cap = start+batch_bytes+644424
    require(parent == returned <= cap and count+7 <= 5*batch_bytes+409 and volume+3591 <= 70000*(cap+81181)+5*batch_bytes,
            "accumulator exceeds its modeled resource allowance")
    changes, rejects = records("_CHANGED_BYTE"), records("_REJECT")
    require(len(changes) == len(rejects) == 1 and rejects[0][0] == "changed-accumulator", "missing late accumulator rejection")
    offset, old, new = map(int,changes[0])
    readers, n, v, stage_count, stage_volume = map(int,rejects[0][1:])
    front = radix["rejected_final_source"]
    require(front["proof_byte_offset"] < offset < proof_bytes and 0 <= old < 256 and new == old^1, "invalid accumulator bit change")
    require((stage_count, stage_volume) == (count, volume) and n == front["observations"]+count and v == front["oracle_volume"]+volume,
            "late accumulator rejection has unexpected prefix work")
    require(front["readers"] < readers < meter["readers"] and n <= min(meter["observations"],16*(1+request_bytes))
            and v <= min(meter["oracle_volume"],112000000*(1+request_bytes)), "late accumulator rejection exceeds the wire allowance")
    return {"parent_bytes": start, "bound_parent_bytes": bound, "lanes": lane_rows,
            "lane_observations": lane_count, "lane_oracle_volume": lane_volume, "batches": rows,
            "opening_bytes": batch_bytes, "observations": count, "oracle_volume": volume,
            "monomial_parent_bytes": returned, "rejected_final_batch": {"proof_byte_offset": offset, "original_byte": old,
            "changed_byte": new, "readers": readers, "observations": n, "oracle_volume": v}}


def monomial_record(lean, replay, request_bytes, proof_path, radix, accumulator, archived):
    def one(label, fields):
        rows = [line.split()[1:] for line in replay if line.startswith("HB_MONOMIAL_" + label + " ")]
        require(len(rows) == 1 and len(rows[0]) == fields, "missing or duplicate monomial " + label)
        return rows[0]

    geometry = [line.split()[1:] for line in lean if line.startswith("HB_MONOMIAL_LAYOUT ")]
    require(geometry == [["19", "4", "3", "2", "14", "21"]], "invalid Lean monomial product shape")
    ntt, product, rows, openings = map(int, one("PROOF", 4))
    require(min(ntt, product, rows, openings) > 0, "empty monomial proof field")
    charged = ntt + rows + openings
    require(radix["proof_bytes"] + accumulator["opening_bytes"] + charged + product <= request_bytes,
            "radix, accumulator and monomial charges exceed submitted bytes")
    case, count, volume, returned = one("TOTAL", 4)
    count, volume, returned = map(int, (count, volume, returned))
    require(case == "archived" and 0 < count <= volume, "invalid monomial meter")
    start = accumulator["monomial_parent_bytes"]
    cap = start + charged + 183653
    require(start < returned <= cap and count <= 5*charged+4420
            and volume <= 65000*(cap+90000)+180000*product+5*charged, "monomial exceeds modeled allowance")
    offset, old, changed = map(int, one("CHANGED_BYTE", 3))
    front = accumulator["rejected_final_batch"]
    require(front["proof_byte_offset"] < offset < proof_path.stat().st_size and changed == old^1 and 0 <= old < 256,
            "invalid final monomial opening mutation")
    with proof_path.open("rb") as stream:
        stream.seek(offset)
        require(stream.read(1) == bytes([old]), "monomial mutation differs from archive at indicated offset")
    rejected, readers, n, v, stage_count, stage_volume = one("REJECT", 6)
    readers, n, v, stage_count, stage_volume = map(int, (readers, n, v, stage_count, stage_volume))
    require(rejected == "changed-monomial" and front["readers"] < readers < archived["readers"]
            and (stage_count, stage_volume) == (count, volume), "final monomial rejection differs from accepted prefix")
    require(n == front["observations"] + count and v == front["oracle_volume"] + volume
            and n <= min(archived["observations"], 16*(1+request_bytes))
            and v <= min(archived["oracle_volume"], 64000000*(1+request_bytes)), "invalid whole-request monomial prefix")
    return {"parent_bytes": start, "ntt_proof_bytes": ntt, "product_proof_bytes": product,
            "row_bytes": rows, "opening_bytes": openings, "observations": count, "oracle_volume": volume,
            "key_switch_parent_bytes": returned, "rejected_final_opening": {"proof_byte_offset": offset,
            "original_byte": old, "changed_byte": changed, "readers": readers, "observations": n, "oracle_volume": v}}


def switch_input_record(lean, replay, request_bytes, proof_path, radix, accumulator, monomial, archived):
    def one(label, fields):
        rows = [line.split()[1:] for line in replay if line.startswith("HB_SWITCH_INPUT_" + label + " ")]
        require(len(rows) == 1 and len(rows[0]) == fields, "missing or duplicate key-switch input " + label)
        return rows[0]

    geometry = [line.split()[1:] for line in lean if line.startswith("HB_SWITCH_INPUT_LAYOUT ")]
    require(geometry == [["13", "14", "9", "4", "256", "2"]], "invalid final key-switch geometry")
    opening_bytes, = map(int, one("PROOF", 1))
    case, *measurements = one("TOTAL", 9)
    start, bound, known, lanes, opening, returned, count, volume = map(int, measurements)
    require(case == "archived" and start == monomial["key_switch_parent_bytes"] and opening_bytes > 0,
            "unexpected key-switch input handoff")
    require(start < bound <= start + 28356 and bound < known <= bound + 18621 and lanes == 9
            and known + 316*lanes < opening < returned, "invalid input-binding or lane transcript lengths")
    cap = start + opening_bytes + 57843
    require(returned <= cap and 0 < count <= 5*opening_bytes+173 and count <= volume <= 10000*cap+5*opening_bytes+7182,
            "key-switch input exceeds the stage budget")
    charged = (radix["proof_bytes"] + accumulator["opening_bytes"] + monomial["ntt_proof_bytes"]
               + monomial["row_bytes"] + monomial["opening_bytes"] + opening_bytes)
    require(charged + monomial["product_proof_bytes"] <= request_bytes and returned <= 3*request_bytes+charged+5386099,
            "invalid cumulative key-switch proof or transcript charge")
    offset, old, changed = map(int, one("CHANGED_BYTE", 3))
    front = monomial["rejected_final_opening"]
    require(front["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and changed == old ^ 1,
            "invalid key-switch input opening mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "key-switch mutation differs from archive at indicated offset")
    rejected, *meter = one("REJECT", 6)
    readers, n, v, stage_count, stage_volume = map(int, meter)
    require(rejected == "changed-switch-input" and front["readers"] < readers < archived["readers"]
            and (stage_count, stage_volume) == (count, volume), "unexpected input-opening rejection work")
    require(n == front["observations"] + count and v == front["oracle_volume"] + volume
            and n <= min(archived["observations"], 16*(1+request_bytes))
            and v <= min(archived["oracle_volume"], 64500000*(1+request_bytes)), "invalid whole-request input prefix")
    return {"parent_bytes": start, "bound_parent_bytes": bound, "known_input_parent_bytes": known,
            "lanes": lanes, "opening_field_key_bytes": opening, "opening_bytes": opening_bytes,
            "observations": count, "oracle_volume": volume, "first_ntt_parent_bytes": returned,
            "rejected_input_opening": {"proof_byte_offset": offset, "original_byte": old, "changed_byte": changed,
                                       "readers": readers, "observations": n, "oracle_volume": v}}


def switch_ntt_record(lean, replay, request_bytes, proof_path, charged_before, switch_input, archived):
    def one(label, fields):
        rows = [line.split()[1:] for line in replay if line.startswith("HB_SWITCH_NTT_" + label + " ")]
        require(len(rows) == 1 and len(rows[0]) == fields, "missing or duplicate final NTT " + label)
        return rows[0]

    layout = next(line.split()[1:] for line in lean if line.startswith("HB_SWITCH_INPUT_LAYOUT "))
    _, children, arity, width, _, polynomials = map(int, layout)
    case, *values = one("TOTAL", 9)
    rows, compressions, batches, indices, readers, count, volume, returned = map(int, values)
    require(case == "archived" and rows == children and polynomials == 2 and width == 4
            and compressions == (arity - 1)*children and batches == indices == 2*children
            and readers == 2*(rows+compressions+batches)+indices, "invalid final transform geometry")
    transform_bytes, = map(int, one("PROOF", 1))
    start = switch_input["first_ntt_parent_bytes"]
    cap = start + transform_bytes + 880796
    require(transform_bytes > 0 and charged_before + transform_bytes <= request_bytes and start < returned <= cap
            and 0 < readers <= count <= 5*transform_bytes+3024 and count <= volume <= 280000*(cap+90000)+5*transform_bytes,
            "final transform loop exceeds its stage budget")
    previous = switch_input["rejected_input_opening"]
    offset, old, changed = map(int, one("CHANGED_BYTE", 3))
    require(previous["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and changed == old ^ 1,
            "invalid final transform opening mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "last transform mutation differs from archive")
    case, *numbers = one("REJECT", 6)
    seen, n, v, stage_count, stage_volume = map(int, numbers)
    require(case == "changed-switch-ntt" and (stage_count, stage_volume) == (count, volume)
            and seen == previous["readers"]+readers and seen < archived["readers"] and n == previous["observations"]+count
            and v == previous["oracle_volume"]+volume and n <= min(archived["observations"], 16*(1+request_bytes))
            and v <= min(archived["oracle_volume"], 80000000*(1+request_bytes)), "invalid last transform rejection work")
    return {"parent_bytes": start, "transform_proof_bytes": transform_bytes, "transforms": rows,
            "coefficient_challenges": compressions, "batch_openings": batches, "index_responses": indices,
            "readers": readers, "observations": count, "oracle_volume": volume, "product_parent_bytes": returned,
            "rejected_last_transform": {"proof_byte_offset": offset, "original_byte": old, "changed_byte": changed,
                                        "readers": seen, "observations": n, "oracle_volume": v}}


def key_product_record(lean, replay, request_bytes, proof_path, charged_before, transforms, archived):
    def one(label, fields):
        rows = [line.split()[1:] for line in replay if line.startswith("HB_KEY_PRODUCT_" + label + " ")]
        require(len(rows) == 1 and len(rows[0]) == fields, "missing or duplicate key product " + label)
        return rows[0]

    layout = [line.split()[1:] for line in lean if line.startswith("HB_KEY_PRODUCT_LAYOUT ")]
    require(layout == [["9", "4", "27", "14", "14", "21"]], "unexpected Lean key product shape")
    arity, width, factors, _, _, _ = map(int, layout[0])
    zero, rows, proofs = map(int, one("PROOF", 3))
    require(min(zero, rows, proofs) > 0 and charged_before + transforms["transform_proof_bytes"] + zero + rows + proofs <= request_bytes,
            "key product encodings exceed the submitted bytes")
    case, *values = one("TOTAL", 10)
    start, bound, challenges, terminal, openings, indices, returned, count, volume = map(int, values)
    require(case == "archived" and start == transforms["product_parent_bytes"] and bound == start+3581 and
            challenges == arity+1 and openings == indices == factors and bound < terminal < returned and
            terminal <= bound+15675+48+9+factors*(9*(width+1)), "invalid key product handoffs or source counts")
    B = rows + proofs
    cap = start+B+235907
    require(returned <= cap and 0 < count <= 5*B+4362 and count <= volume <= 270000*(cap+14000)+180000*zero+5*B,
            "key product exceeds the modeled stage allowance")
    previous = transforms["rejected_last_transform"]
    offset, old, changed = map(int, one("CHANGED_BYTE", 3))
    require(previous["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and changed == old ^ 1,
            "invalid key product authentication mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "key product mutation differs from the archive")
    rejected, *totals = one("REJECT", 6)
    readers, n, v, stage_h, stage_v = map(int, totals)
    require(rejected == "changed-key-product" and (stage_h, stage_v) == (count, volume) and
            readers == previous["readers"]+2*challenges+3*openings and readers < archived["readers"] and
            n == previous["observations"]+count and v == previous["oracle_volume"]+volume and
            n <= min(archived["observations"],16*(1+request_bytes)) and v <= min(archived["oracle_volume"],95000000*(1+request_bytes)),
            "unexpected key product rejection prefix")
    return {"parent_bytes": start, "bound_parent_bytes": bound, "zero_challenges": challenges,
            "terminal_parent_bytes": terminal, "single_openings": openings, "index_responses": indices,
            "zero_proof_bytes": zero, "row_bytes": rows, "opening_bytes": proofs, "observations": count,
            "oracle_volume": volume, "radix_parent_bytes": returned, "rejected_last_opening": {"proof_byte_offset": offset,
            "original_byte": old, "changed_byte": changed, "readers": readers, "observations": n, "oracle_volume": v}}


def key_linear_record(lean, replay, request_bytes, proof_path, charged_before, product, archived):
    def one(label, fields):
        entries = [line.split()[1:] for line in replay if line.startswith("HB_KEY_LINEAR_" + label + " ")]
        require(len(entries) == 1 and len(entries[0]) == fields, "missing or duplicate final linear " + label)
        return entries[0]

    layout = [line.split()[1:] for line in lean if line.startswith("HB_KEY_LINEAR_LAYOUT ")]
    require(layout == [["13", "14", "28", "27", "3", "13", "2048", "9", "4"]], "unexpected final radix geometry")
    _, _, sources, _, _, requests, _, variables, _ = map(int, layout[0])
    size = int(one("PROOF", 1)[0])
    require(size > 0 and charged_before + size <= request_bytes, "final linear proof exceeds the submitted bytes")
    case, *values = one("TOTAL", 13)
    start, bound, assembled, linear, first, challenges, openings, indices, returned, bindings, count, volume = map(int, values)
    require(case == "archived" and start == product["radix_parent_bytes"] and start < bound < assembled < linear and
            bound <= start+2122 and assembled <= start+3088 and linear <= assembled+7192 and
            first == linear+300*variables and first < returned <= start+size+236336, "invalid final radix transcript bounds")
    require(challenges == variables and openings == indices == sources and bindings == requests and
            0 < count <= 5*size+580 and count <= volume <= 276000*(start+size+236338)+5*size,
            "invalid final linear work or source counts")
    previous = product["rejected_last_opening"]
    offset, old, changed = map(int, one("CHANGED_BYTE", 3))
    require(previous["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and changed == old ^ 1,
            "invalid final linear authentication mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "final linear mutation differs from the archive")
    case, *totals = one("REJECT", 6)
    readers, n, v, stage_h, stage_v = map(int, totals)
    require(case == "changed-key-linear" and (stage_h, stage_v) == (count, volume) and
            readers == previous["readers"]+2*challenges+3*openings and readers < archived["readers"] and
            n == previous["observations"]+count and v == previous["oracle_volume"]+volume and
            n <= min(archived["observations"],16*(1+request_bytes)) and v <= min(archived["oracle_volume"],104000000*(1+request_bytes)),
            "unexpected final linear rejection prefix")
    return {"parent_bytes": start, "bound_parent_bytes": bound, "assembly_parent_bytes": assembled, "linear_parent_bytes": linear,
            "opening_parent_bytes": first, "challenges": challenges, "single_openings": openings, "index_responses": indices,
            "linear_proof_bytes": size, "lookup_parent_bytes": returned, "lookup_bindings": bindings, "observations": count,
            "oracle_volume": volume, "rejected_last_opening": {"proof_byte_offset": offset, "original_byte": old,
            "changed_byte": changed, "readers": readers, "observations": n, "oracle_volume": v}}


def key_comparison_record(lean, replay, request_bytes, proof_path, linear, archived):
    def row(tag, size, case=None):
        entries = [line.split()[1:] for line in replay if line.startswith(tag + " ")]
        require(len(entries) == 1 and len(entries[0]) == size + int(case is not None), "invalid " + tag)
        fields = entries[0]
        if case is not None:
            require(fields[0] == case, "unexpected case for " + tag)
            fields = fields[1:]
        return list(map(int, fields))

    require([line for line in lean if line.startswith("HB_KEY_BODY_LAYOUT ")] ==
            ["HB_KEY_BODY_LAYOUT 13 64 27 11 288 1"], "unexpected key comparison geometry")
    start, prepared, grouped, flat, retained, child, fh, fv = row("HB_KEY_PRELUDE_FORK", 8, "archived")
    frame = transcript_frame_bytes
    require(start == linear["lookup_parent_bytes"] and start <= prepared <= start+23195 and
            13*64+3 <= flat and grouped == flat+11 and grouped <= 7614, "invalid final multiplicity encoding")
    seed = prepared + frame(b"shared lookup grouped multiplicities", grouped) + frame(b"extension lookup multiplicities", flat)
    seed += frame(b"classical extension lookup child v1", len(b"packed extension tuple lookup")) + frame(b"classical child seed", 8)
    checkpoint = retained + frame(b"parent checkpoint", 0)
    identity = child - frame(b"typed extension identity", 80)
    require(retained == seed+frame(b"classical child seed", 64) and retained <= start+39557 and 0 < identity < child <= 2048 and
            fh == 7 and fv == 2*(1+seed)+2*(1+checkpoint)+1+identity+2*(1+len(b"HasteBoots consumed field bytes v1")),
            "final child fork disagrees with transcript framing")
    hashes, offsets, points, hd, od, ed, words, returned, ch, cv = row("HB_KEY_PRELUDE_COLLECTOR", 10, "archived")
    degree = PROFILE["descriptor"]["extension_degree"]
    require(hashes == points == offsets == 13 and words == degree*11 and hd == od == degree*hashes and ed == words*points,
            "final challenge dimensions or retries differ")
    require(collector_frames(child, hashes, points, degree, words) == (cv, returned) and ch == hd+od+ed+3*(hashes+points+offsets),
            "final collector disagrees with reconstructed readers")
    f, g = 2*hashes+hd+od+1, points+ed
    statement, infos, rounds, packet, draws, scalar_bytes, sh, sv, terminal, close_h, close_v, helper = row("HB_KEY_BODY_TOTAL", 12, "archived")
    require(0 < statement <= 1214 and infos == 2*hashes and rounds == 11 and 0 < packet <= 3892 and draws == degree*rounds and
            sh == draws+3*rounds and 0 < terminal <= 1597, "unexpected final scalar schedule or message lengths")
    fingerprint = scalar_bytes+frame(b"shared lookup terminal values", terminal)+frame(b"classical child finish", 8)
    require(close_h == 4 and close_v == 2*(1+checkpoint)+2*(1+fingerprint) and
            helper == retained+frame(b"classical extension lookup child v1", 64) and helper <= start+39673,
            "final lookup close disagrees with transcript framing")
    t = rounds+draws+1
    ticks = 4*f+3*g
    key = 4608+1470*f+760*g+8192*t
    require(f <= 1024 and g <= 8192 and t <= 512 and scalar_bytes <= key and
            sh <= 3*t and sv <= 3*t*(key+1) and ch <= ticks and cv <= ticks*(4096+1470*f+760*g),
            "final comparison exceeds the Lean sampler bounds")
    previous = linear["rejected_last_opening"]
    offset, old, new = row("HB_KEY_BODY_CHANGED_BYTE", 3)
    require(previous["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and new == old ^ 1,
            "invalid final terminal mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "final terminal byte differs from the archive")
    readers, n, v, last_h, last_v = row("HB_KEY_BODY_REJECT", 5, "changed-key-terminal")
    require((last_h, last_v) == (sh, sv) and readers == previous["readers"]+4+2*(hashes+points+offsets+rounds) and
            n == previous["observations"]+fh+ch+sh and v == previous["oracle_volume"]+fv+cv+sv and
            n < archived["observations"] and v < archived["oracle_volume"] and
            n <= 16*(1+request_bytes) and v <= 105000000*(1+request_bytes), "unexpected final terminal rejection prefix")
    return {"lookup_parent_bytes": start, "prepared_parent_bytes": prepared, "grouped_bytes": grouped, "flattened_bytes": flat,
            "retained_parent_bytes": retained, "initialized_child_bytes": child, "fork_observations": fh, "fork_oracle_volume": fv,
            "compression_fields": hashes, "reciprocal_fields": offsets, "equality_fields": points, "words_per_equality_point": words,
            "lookup_ticks": f, "equality_ticks": g, "collector_observations": ch, "collector_oracle_volume": cv,
            "returned_child_bytes": returned, "statement_bytes": statement, "scalar_claims": infos, "scalar_rounds": rounds,
            "maximum_round_packet_bytes": packet, "scalar_ticks": t, "scalar_bytes": scalar_bytes, "scalar_observations": sh,
            "scalar_oracle_volume": sv, "terminal_bytes": terminal, "close_observations": close_h, "close_oracle_volume": close_v,
            "first_helper_parent_bytes": helper, "rejected_terminal": {"proof_byte_offset": offset, "original_byte": old,
            "changed_byte": new, "readers": readers, "observations": n, "oracle_volume": v}}


def key_source_record(replay, request_bytes, proof_path, charged, body, archived):
    def row(label, size, case=None):
        rows = [line.split()[1:] for line in replay if line.startswith("HB_KEY_SOURCE_" + label + " ")]
        require(len(rows) == 1 and len(rows[0]) == size + int(case is not None), "invalid final source record " + label)
        values = rows[0]
        if case is not None:
            require(values[0] == case, "unexpected final source case")
            values = values[1:]
        return list(map(int, values))

    hbytes, bbytes = row("PROOF", 2)
    require(min(hbytes, bbytes) > 0 and charged+hbytes+bbytes <= request_bytes, "final openings exceed request bytes")
    helpers, batches, returned, claims, sealed, extraction, hh, hv, bh, bv, total = row("TOTAL", 11, "archived")
    start = body["lookup_parent_bytes"]
    helper_limit = start+hbytes+195673
    batch_limit = returned+bbytes+1692974
    require(helpers == 13 and batches == 18 and body["first_helper_parent_bytes"] < returned <= helper_limit and
            0 < claims <= 27*32768 and returned+claims < sealed <= returned+claims+128 and sealed < extraction <= batch_limit,
            "unexpected final helper, claim, seal or extraction handoff")
    require(0 < hh <= 5*hbytes+182 and 0 < bh <= 5*bbytes+378 and hh+bh == total and
            hh <= hv <= 127972*helper_limit+5*hbytes and bh <= bv <= 265788*(batch_limit+25291)+5*bbytes,
            "final openings exceed the Lean bounds")
    offset, old, changed = row("CHANGED_BYTE", 3)
    previous = body["rejected_terminal"]
    require(previous["proof_byte_offset"] < offset < proof_path.stat().st_size and 0 <= old < 256 and changed == old ^ 1,
            "invalid final source authentication mutation")
    with proof_path.open("rb") as proof:
        proof.seek(offset)
        require(proof.read(1) == bytes([old]), "final source authentication byte differs from the archive")
    readers, n, v, stage_h, stage_v = row("REJECT", 5, "changed-key-source")
    require(readers == previous["readers"]+2+3*(helpers+batches) and n == previous["observations"]+body["close_observations"]+total and
            v == previous["oracle_volume"]+body["close_oracle_volume"]+hv+bv and stage_h == total and stage_v == hv+bv and
            n < archived["observations"] and v < archived["oracle_volume"] and n <= 16*(1+request_bytes) and v <= 108000000*(1+request_bytes),
            "final source rejection differs from the complete comparison prefix")
    return {"helper_openings": helpers, "source_batches": batches, "helper_opening_bytes": hbytes, "batch_opening_bytes": bbytes,
            "helper_parent_bytes": body["first_helper_parent_bytes"], "completed_helper_parent_bytes": returned,
            "source_claim_bytes": claims, "sealed_parent_bytes": sealed, "extraction_parent_bytes": extraction,
            "helper_observations": hh, "helper_oracle_volume": hv, "batch_observations": bh, "batch_oracle_volume": bv,
            "rejected_last_source": {"proof_byte_offset": offset, "original_byte": old, "changed_byte": changed,
            "readers": readers, "observations": n, "oracle_volume": v},
            "accepted_extraction": {"readers": archived["readers"]-readers, "observations": archived["observations"]-n,
            "oracle_volume": archived["oracle_volume"]-v}}


def verify_trace(trace, prefix):
    reader_count = trace.unsigned()
    observations = volume = 0
    for _ in range(reader_count):
        shared = trace.unsigned()
        require(shared <= len(prefix), "invalid reader key prefix")
        key = prefix[:shared] + trace.take(trace.unsigned())
        chunk_count = trace.unsigned()
        outputs = b"".join(trace.take(trace.unsigned()) for _ in range(chunk_count))
        require(hashlib.shake_256(key).digest(len(outputs)) == outputs, "SHAKE output mismatch")
        observations += 1 + chunk_count
        volume += (1 + chunk_count) * (1 + len(key))
    require(trace.at == len(trace.data), "trailing reader trace")
    return reader_count, observations, volume


def verify_opening_readers(trace, parent, lean, replay):
    readers, observations, volume = verify_trace(trace, parent)
    reports = [line.split()[1:] for line in lean if line.startswith("HB_OPENING_READERS ")]
    require(len(reports) == 1 and len(reports[0]) == 5, "missing Lean opening reader comparison")
    fields, draws, columns, distinct, supplied = map(int, reports[0])
    require(readers == 3 and observations == draws + 5 and 0 < fields <= draws,
            "inconsistent opening reader trace")
    require(0 < supplied < distinct <= columns, "unexpected first opening column rejection")
    require(f"Captured {readers} opening readers and {distinct} distinct columns before rejection." in replay,
            "native and modeled opening reader summaries differ")
    return {"readers": readers, "observations": observations, "oracle_volume": volume,
            "fields": fields, "field_draws": draws, "column_draws": columns,
            "distinct_columns": distinct, "supplied_columns": supplied}


def verify_opening_workers(trace, distinct, replay, lean):
    require(trace.unsigned() == distinct, "wrong worker column count")
    claimed_leaf = trace.take(64)
    require(trace.unsigned() == 2, "wrong number of worker traces")
    leaf_domain = b"HasteBoots/mw-column/v1"
    row_tail = None
    for workers in (1, 4):
        require(trace.unsigned() == workers, "unexpected worker pool size")
        count = trace.unsigned()
        require(0 < count <= distinct, "invalid worker trace length")
        slots = []
        for _ in range(count):
            slot = trace.unsigned()
            leaf_input = trace.take(trace.unsigned())
            digest = trace.take(64)
            require(slot < distinct, "worker trace slot is out of range")
            require(leaf_input.startswith(leaf_domain), "wrong column leaf domain")
            row = type(trace)(leaf_input[len(leaf_domain):])
            width = row.unsigned()
            require(width > 0 and row.unsigned() == slot, "worker row does not identify its slot")
            tail = tuple(row.unsigned() for _ in range(width - 1))
            require(row.at == len(row.data), "trailing column row bytes")
            if row_tail is None:
                row_tail = tail
            require(tail == row_tail, "worker columns do not share the fixture row tail")
            require(hashlib.sha512(leaf_input).digest() == digest, "worker hash differs")
            require(digest != claimed_leaf, "worker did not fail the leaf digest check")
            slots.append(slot)
        require(len(slots) == len(set(slots)), "repeated worker slot")
        require(workers != 1 or slots == [0], "serial worker did not stop after the first slot")
        require(f"With {workers} Rayon workers, authentication rejected after hashing slots {slots} of {distinct}."
                in replay, "worker trace disagrees with the replay")
        require(f"HB_OPENING_WORKERS {workers} {count}" in lean,
                "worker trace disagrees with the Lean column check")
    require(trace.at == len(trace.data), "trailing worker trace bytes")


def check_source_patch(source, patch):
    # The checked-in patch can use different hunk boundaries from git diff.
    # Apply it to a temporary index and compare the resulting tracked files.
    with tempfile.TemporaryDirectory(prefix="hasteboots-patch-index-") as scratch:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(scratch) / "index"))
        git = ["git", "-C", str(source)]
        subprocess.run([*git, "read-tree", "HEAD"], env=env, check=True)
        subprocess.run([*git, "apply", "--cached", "-"], env=env, input=patch, check=True)
        result = subprocess.run([*git, "diff", "--quiet", "--no-ext-diff"], env=env)
        require(result.returncode == 0, "unexpected source changes")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("vector", type=Path)
    args = parser.parse_args()
    source, vector = args.source.resolve(), args.vector.resolve()
    git = lambda *cmd: subprocess.check_output(["git", "-C", str(source), *cmd])
    require(git("rev-parse", "HEAD").decode().strip() == PROFILE["source_commit"], "wrong Rust commit")
    patch = (HERE / "export-vector.patch").read_bytes()
    check_source_patch(source, patch)
    sys.path.insert(0, str(source / "tools"))
    from classical_profile_descriptor import Reader, decode_descriptor
    lines = (vector / "run.log").read_text().splitlines()

    def row(prefix):
        matches = [line.removeprefix(prefix) for line in lines if line.startswith(prefix)]
        require(len(matches) == 1, f"expected one {prefix} record")
        return json.loads(matches[0])

    header = row("HB_CLASSICAL_PROFILE ")
    result = row("HB_CLASSICAL_VALIDATION ")
    timing = row("HB_FIXTURE_TIMING ")
    descriptor = (vector / "descriptor.bin").read_bytes()
    require(descriptor.hex() == header["descriptor_bincode_hex"], "descriptor bytes differ")
    require(decode_descriptor(descriptor) == PROFILE["descriptor"], "unexpected profile geometry")
    profile_id = hashlib.sha512(b"HasteBoots classical profile v1" + descriptor).hexdigest()
    require(profile_id == PROFILE["profile_id_sha512"] == header["profile_id_sha512"] == result["profile_id_sha512"], "profile ID mismatch")
    require(hashlib.sha512(descriptor).hexdigest() == PROFILE["profile_descriptor_sha512"] == header["profile_descriptor_sha512"] ==
            result["profile_descriptor_sha512"], "descriptor digest mismatch")
    for key in ("protocol_version", "ring_dimension", "lwe_dimension", "output_dimension"):
        require(result[key] == PROFILE[key], f"unexpected {key}")
    for key in ("decoded_verified", "altered_output_rejected", "original_size"):
        require(result[key] is True, f"missing {key}")
    public_files = ("descriptor.bin", "statement.bin", "setup.bin", "wire-sample.bin",
                    "challenge-proof.bin", "role-contexts.bin", "first-challenge.bin", "zerocheck-readers.bin",
                    "opening-proof.bin", "opening-parent.bin", "opening-zerocheck.bin")
    for name in public_files:
        require((vector / name).read_bytes() == (HERE / "public-vector" / name).read_bytes(),
                f"compact public fixture differs for {name}")
    hashes = {name: sha256(vector / name) for name in ("descriptor.bin", "proof.bin", *public_files[1:])}
    for name, key in (("proof.bin", "proof_sha256"), ("setup.bin", "trusted_setup_sha256"),
                      ("statement.bin", "statement_sha256")):
        require(hashes[name] == result[key], f"{name} digest mismatch")
    require((vector / "proof.bin").stat().st_size == result["proof_bytes"], "proof length mismatch")
    require((source / "vfhe/examples/calibrated_replay.rs").read_bytes() == (HERE / "calibrated_replay.rs").read_bytes(),
            "wrong replay harness")
    require((source / "vfhe/examples/calibrated/statement_reader.rs").read_bytes() ==
            (HERE / "statement_reader.rs").read_bytes(), "wrong statement decoder")
    require((source / "vfhe/examples/calibrated/public-vector/descriptor.bin").read_bytes() ==
            descriptor, "compiled calibration descriptor differs from verified descriptor")
    require((source / "vfhe/examples/calibrated/entry.rs").read_bytes() ==
            (HERE / "entry.rs").read_bytes(), "wrong byte verifier entrypoint")
    replay = (vector / "replay.log").read_text().splitlines()
    require("Both entrypoints rejected wrong child counts after 61 ordered context hashes and no transcript readers."
            in replay, "missing native child-count checks")
    require("Checked native rejection of the profile, version and all three ciphertext dimensions." in
            replay, "missing native preflight checks")
    challenge_size = (vector / "first-challenge.bin").stat().st_size
    require(challenge_size > 0 and f"Captured the native first challenge input ({challenge_size} bytes)." in replay,
            "missing native challenge capture")
    lean = (vector / "lean-public.log").read_text().splitlines()
    require(f"Lean matched all {challenge_size} bytes of the native first challenge." in lean,
            "missing first challenge comparison")
    def verify_capture(name, prefix):
        return verify_trace(Reader((vector / name).read_bytes()), prefix)

    reader_count, observations, volume = verify_capture("zerocheck-readers.bin", (vector / "first-challenge.bin").read_bytes())
    parent = (vector / "opening-parent.bin").read_bytes()
    size = (vector / "opening-proof.bin").stat().st_size + (vector / "statement.bin").stat().st_size
    full_readers, full_obs, full_volume = verify_capture("opening-zerocheck.bin", parent)
    opening_file = vector / "opening-readers.bin"
    opening_readers = verify_opening_readers(Reader(opening_file.read_bytes()), parent, lean, replay)
    hashes[opening_file.name] = sha256(opening_file)
    worker_file = vector / "opening-workers.bin"
    verify_opening_workers(Reader(worker_file.read_bytes()), opening_readers["distinct_columns"], replay, lean)
    hashes[worker_file.name] = sha256(worker_file)
    require(full_readers == 40, "incomplete Hadamard zerocheck")
    require(f"Captured the {len(parent)}-byte native opening parent after all 20 Hadamard challenges." in replay,
            "missing native opening parent")
    require(f"HB_OPENING_PARENT {size} {len(parent)} {full_obs} {full_readers} {full_volume}" in lean,
            "native and modeled completed zerocheck differ")
    require(len(parent) <= 46*size+23665, "opening parent exceeds its proved size bound")
    require(f"Captured {reader_count} SHAKE readers through native rejection." in replay, "missing native reader trace")
    require(f"Lean matched all {observations} SHAKE observations across {reader_count} readers through zerocheck rejection." in lean,
            "missing modeled zerocheck trace comparison")
    require(f"Modeled zerocheck oracle work: {volume}." in lean, "reader volume differs from the Lean model")
    require("Verified the archived proof in a fresh process and rejected the changed output." in
            replay, "missing separate-process replay")
    require("Lean matched the public fixture, decoded the compact Rust proof and rejected all three framing mutations." in
            lean, "missing Lean public and proof wire checks")
    transcript_meters = {}
    for line in replay:
        if line.startswith("HB_TRANSCRIPT_METER "):
            _, case, readers, observations_seen, volume_seen = line.split()
            require(case not in transcript_meters, "duplicate native transcript meter")
            readers, observations_seen, volume_seen = map(int, (readers, observations_seen, volume_seen))
            require(0 < readers <= observations_seen <= volume_seen, "invalid native transcript meter")
            transcript_meters[case] = {"readers": readers, "observations": observations_seen,
                                       "oracle_volume": volume_seen}
    require(transcript_meters.keys() == {"archived", "altered"}, "missing native transcript meters")
    with (vector / "proof.bin").open("rb") as proof:
        require(proof.read(64).hex() == profile_id, "proof header profile mismatch")
    require((vector / "setup.bin").read_bytes()[:64].hex() == profile_id, "setup header profile mismatch")
    binary = source / "target/release/examples" / PROFILE["cargo_example"]
    request_bytes = result["proof_bytes"] + (vector / "statement.bin").stat().st_size
    first_sampler = ntt_sampling(lean, replay, request_bytes)
    transforms = ntt_stage(lean, replay, request_bytes, first_sampler, transcript_meters["archived"])
    archived = transcript_meters["archived"]
    first = radix_half_record(lean, replay, request_bytes, transforms, archived, first_half=True)
    second_rows = [line.replace("HB_SECOND_", "HB_", 1) for line in replay if line.startswith("HB_SECOND_")]
    second = radix_half_record(lean, second_rows, request_bytes, first["batches"], archived, first_half=False)
    pair = radix_pair_record(first, second, replay, request_bytes, archived, result["proof_bytes"])
    accumulator = accumulator_record(lean, replay, request_bytes, result["proof_bytes"], pair, archived)
    monomial = monomial_record(lean, replay, request_bytes, vector / "proof.bin", pair, accumulator, archived)
    switch_input = switch_input_record(lean, replay, request_bytes, vector / "proof.bin", pair, accumulator, monomial, archived)
    charged = (pair["proof_bytes"] + accumulator["opening_bytes"] + monomial["ntt_proof_bytes"] + monomial["row_bytes"]
               + monomial["product_proof_bytes"] + monomial["opening_bytes"] + switch_input["opening_bytes"])
    final_transforms = switch_ntt_record(lean, replay, request_bytes, vector / "proof.bin", charged, switch_input, archived)
    product = key_product_record(lean, replay, request_bytes, vector / "proof.bin", charged, final_transforms, archived)
    charged += final_transforms["transform_proof_bytes"] + product["row_bytes"] + product["opening_bytes"] + product["zero_proof_bytes"]
    key_linear = key_linear_record(lean, replay, request_bytes, vector / "proof.bin", charged, product, archived)
    key_body = key_comparison_record(lean, replay, request_bytes, vector / "proof.bin", key_linear, archived)
    record = {
        "profile_id_sha512": profile_id, "source_commit": PROFILE["source_commit"],
        "cargo_lock_sha256": sha256(source / "Cargo.lock"),
        "harness_patch_sha256": sha256(HERE / "export-vector.patch"),
        "binary_sha256": sha256(binary), "replay_binary_sha256": sha256(binary.parent / "calibrated_replay"), "sha256": hashes, "timing": timing, "result": result,
        "native_transcript_meters": transcript_meters,
        "first_ntt_field_sampling": first_sampler,
        "ntt_stage": transforms,
        "first_radix_linear": first["linear"],
        "first_comparison_preparation": first["preparation"],
        "first_lookup_fork": first["fork"],
        "first_lookup_collector": first["collector"],
        "first_lookup_body": first["body"],
        "first_lookup_helpers": first["helpers"],
        "first_lookup_batches": first["batches"],
        "first_radix_proof_bytes": first["proof_bytes"],
        "second_radix": second,
        "radix_pair": pair,
        "accumulator": accumulator,
        "monomial": monomial,
        "key_switch_input": switch_input,
        "key_switch_transforms": final_transforms,
        "key_switch_product": product,
        "key_switch_radix_linear": key_linear,
        "key_switch_comparison_body": key_body,
        "key_switch_comparison_openings": key_source_record(replay, request_bytes, vector / "proof.bin",
            charged+key_linear["linear_proof_bytes"], key_body, archived),
        "native_opening_fields": opening_fields(lean, replay, transcript_meters),
        "completed_hadamard_zerocheck": {"request_bytes": size, "opening_parent_bytes": len(parent),
                                         "readers": full_readers, "observations": full_obs, "oracle_volume": full_volume},
        "first_hadamard_opening_rejection": opening_readers,
        "compact_zerocheck": {"readers": reader_count, "observations": observations, "oracle_volume": volume},
    }
    (vector / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
