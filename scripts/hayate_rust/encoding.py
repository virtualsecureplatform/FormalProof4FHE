"""Lower release Serde field visits for parameters and transcript messages to Lean.

Only the supported struct, unit enum, and single-field enum shapes are
accepted. Check the entire generated serializer, including omissions, against
the declaration. Rust field indices are declaration indices even for skipped
fields. The Lean output uses the concrete bincode integer and buffer writers.
"""
import os
from pathlib import Path
import re
import subprocess
import tomllib


def require(condition, message):
    if not condition:
        raise RuntimeError(f"review Rust encoding: {message}")


def expand(root, scratch, target, packages=("pcs", "algebra", "helper", "snarks", "sumcheck")):
    lock = tomllib.loads((root / "Cargo.lock").read_text())
    for name, digest in [
        ("serde", "4148590afebada386688f18773da617792bf2ef03ffc1e4cbd2b1d45b023e0ba"),
        ("serde_derive", "e7a5d71263a5a7d47b41f6b3f06ba276f10cc18b0931f1799f710578e2309348"),
    ]:
        crate, = [c for c in lock["package"] if c["name"] == name]
        require(crate["version"] == "1.0.229" and crate.get("checksum") == digest, name)
    for pkg in packages:
        path = scratch / f"{pkg}.rs"
        log = scratch / f"{pkg}.expanded.log"
        cmd = ["cargo", "+nightly-2026-06-01", "rustc", "--release", "--locked", "--offline",
               "-p", pkg, "--lib", "--", "-Zunpretty=expanded"]
        env = {**os.environ, "RUST_MIN_STACK": "67108864", "CARGO_TARGET_DIR": str(target)}
        with path.open("w") as output, log.open("w") as messages:
            subprocess.run(cmd, cwd=root, env=env, check=True, stdout=output, stderr=messages)


def compact(s):
    return re.sub(r"\s+", "", s)


def body(text, header, indent):
    matches = re.findall(r"^" + indent + header + r" \{\n(.*?)^" + indent + r"\}$",
                         text, flags=re.M | re.S)
    require(len(matches) == 1, header)
    return matches[0]


def serializer(scope, name, indent):
    # Keep the impl bounds and exact method body. Only the whitespace
    # inserted by rustc's pretty printer is discarded.
    impl = body(scope, r"impl(?:<[^>]+>)? _serde::Serialize for " + name +
                r"(?:<[^>]+> where[^{]+)?", indent + "        ")
    header = ("fn serialize<__S>(&self, __serializer: __S)"
              "-> _serde::__private229::Result<__S::Ok, __S::Error> where"
              "__S: _serde::Serializer {")
    code = compact(impl)
    require(code.startswith(compact(header)) and code.endswith("}"), "method for " + name)
    return code[len(compact(header)):-1]


def fields(scope, name, indent):
    declaration = body(scope, r"pub struct " + name + r"(?:<F, E>)?", indent)
    result = []
    mode = ""
    for row in declaration.splitlines():
        row = row.strip()
        if row.startswith("///"):
            continue
        if row.startswith("#["):
            require(not mode and row in ('#[serde(skip)]',
                    '#[serde(skip_serializing_if = "Option::is_none")]'), name + ": " + row)
            mode = "skip" if row == "#[serde(skip)]" else "optional"
            continue
        match = re.fullmatch(r"(?:pub )?(\w+): (.+),", row)
        require(match is not None, name + ": " + row)
        field, ty = match.groups()
        require(mode != "skip" or ty == "PhantomData<E>", field)
        require(mode != "optional" or ty == "Option<()>", field)
        result.append((field, ty, mode))
        mode = ""
    require(not mode and result, "empty or incomplete " + name)
    return result


def record(scope, name, indent, seen=None):
    if seen is None:
        seen = fields(scope, name, indent)
    count, calls = "false as usize", ""
    api = "_serde::ser::SerializeStruct::"
    for field, _, mode in seen:
        if mode == "skip":
            continue
        call = f'{api}serialize_field(&mut __serde_state,"{field}", &self.{field})?;'
        if mode == "optional":
            guard = f"Option::is_none(&self.{field})"
            count += f" + if {guard} {{ 0 }} else {{ 1 }}"
            calls += (f"if !{guard} {{ {call} }} else {{"
                      f'{api}skip_field(&mut __serde_state,"{field}")?; }}')
        else:
            count += " + 1"
            calls += call
    expected = ("let mut __serde_state = _serde::Serializer::serialize_struct("
                f'__serializer,"{name}",{count})?;{calls}{api}end(__serde_state)')
    require(serializer(scope, name, indent) == compact(expected), name + " field visits")
    return seen


def variants(scope, name, indent, kinds, unit):
    calls = ""
    for i, field in enumerate(kinds):
        k = "unit" if unit else "newtype"
        arg, value = ("", "") if unit else ("(ref __field0)", ", __field0")
        calls += (f"{name}::{field}{arg} => _serde::Serializer::serialize_{k}_variant("
                  f'__serializer,"{name}",{i}u32,"{field}"{value}),')
    require(serializer(scope, name, indent) == compact("match *self {" + calls + "}"),
            name + " variants")


# Public transcript record fields in the release type projection, checked
# independently against rustc's expanded Serde derives.
RECORDS = {
    "algebra::matrix_weighted::Matrix": "width values",
    "algebra::matrix_weighted::MatrixPair": "zero one",
    "pcs::matrix_weighted::Commitment": "root",
    "pcs::whir::LiftRowLayout": "phys_rows row_map",
    "pcs::whir::SumcheckPoly": "c0 c1 c2",
    "snarks::packed_accumulator::Shape": "polynomial_size rounds padded_rounds",
    "snarks::packed_bootstrap_key::PublicKey": "roots context polynomial_size rounds basis_bits",
    "snarks::packed_decomposition::Config": "basis_bits logical_len repetitions",
    "snarks::packed_extension_lookup::canonical::gkr::CubicPoly": "c0 c1 c2 c3",
    "snarks::packed_extension_lookup::canonical::gkr::VirtualLinear": "constant terms",
    "snarks::packed_extension_lookup::deferred::Request": "config source_slots",
    "snarks::packed_key_switch::Config": "n lwe bits repetitions",
    "snarks::packed_key_switch::ExpectedKey": "config context roots",
    "snarks::packed_monomial::Plan": "polynomial_size rotations padded_rounds",
    "snarks::packed_pbs::Config": "n lwe br_bits ks_bits lut_step repetitions",
    "snarks::packed_pbs::VerifierSetup": "config br ks ks_embedded_in_br",
    "snarks::packed_pbs::canonical::GeneralPbsStatement": "input_a input_b lut output_a output_b",
    "snarks::packed_pbs::canonical::PublicStatement": "left_a left_b right_a right_b output_a output_b",
    "snarks::packed_tuple_lookup::Config": "logical_len table repetitions",
    "sumcheck::packed::PackedShape": "num_vars width num_factors terms",
}



def transcript_records(folder):
    sources = {}
    for item, names in RECORDS.items():
        pkg, *modules, name = item.split("::")
        if pkg not in sources:
            sources[pkg] = (folder / f"{pkg}.rs").read_text()
        scope, indent = sources[pkg], ""
        for mod in modules:
            scope = body(scope, r"(?:pub(?:\(crate\))? )?mod " + mod, indent)
            indent += "    "
        if item == "algebra::matrix_weighted::Matrix":
            # Opaque in the release ULLBC. Its generic instantiation is
            # checked there, and the fields and visits are checked here.
            decl = body(scope, r"pub struct Matrix<F>", indent)
            require(compact(decl) == "width:usize,values:Vec<F>,", item)
        record(scope, name, indent, [(s, "", "") for s in names.split()])

    helper = (folder / "helper.rs").read_text()
    ct = body(helper, "pub mod classical_transcript", "")
    fs = body(helper, "pub mod transcript", "")
    for scope, method in [(ct, """
        pub fn append_message<T: Serialize>(&mut self, label: &[u8],
            message: &T) -> Result<(), bincode::error::EncodeError> {
            let bytes = bincode::serde::encode_to_vec(message, bincode::config::standard())?;
            self.append_bytes(label, &bytes);
            Ok(())
        }
    """), (fs, """
        fn append_message<M: Serialize>(&mut self, label: &'static [u8], msg: &M) {
            if let Some((bytes, _)) = &mut self.classical {
                bytes.append_message(label, msg).expect("serializable public message");
                return;
            }
            self.transcript.append_message(label,
                &bincode::serde::encode_to_vec(msg,bincode::config::standard()).unwrap());
        }
    """)]:
        require(compact(scope).count(compact(method)) == 1, "append_message")



def profile_member(field, ty, mode, _):
    require(not mode, field)
    x = "x." + field
    return {
        "u32": f"[version {x}]",
        "usize": f"[number {x}.val]",
        "Option<usize>": f"optional {x}",
        "[Role; 4]": f"{x}.val.flatMap emitRole",
        "Backend": f"emitBackend {x}",
        "Specification": f"emitSpecification {x}",
        "String": f"string (utf8 {x})",
        "&'static str": f"string (data {x})",
        "Vec<u128>": f"sequence false long {x}.val",
        "bool": f"[flag {x}]",
    }[ty]


def params_member(fixed):
    def member(field, ty, mode, index):
        x = f"(x.get {index})"
        if mode == "optional":
            return f"marked {x}"
        require(not mode, field)
        return {
            "usize": f"[put {fixed} {x}.num]",
            "Vec<usize>": f"cells {fixed} (put {fixed}) {x}",
            "Vec<F>": f"cells {fixed} raw {x}",
            "bool": f"[flag (decide ({x}.tag ≠ 0))]",
            "String": f"string (contents {x})",
            "F": f"[raw {x}.num]",
            "Parameters<F, E>": f"emitWhir {fixed} {x}",
            "InnerParams<F, E>": f"emitInner {x}",
        }[ty]
    return member


def emit(name, ty, visits, member):
    parts = [member(field, rust, mode, i)
             for i, (field, rust, mode) in enumerate(visits) if mode != "skip"]
    return f"def emit{name} {ty} : Parts :=\n  " + " ++\n  ".join(parts)


def generated(folder):
    transcript_records(folder)
    pcs = (folder / "pcs.rs").read_text()
    gold = body((folder / "algebra.rs").read_text(), "mod goldilocks", "")
    require(compact(body(gold, "impl Serialize for Goldilocks", "    ")) ==
            compact("""#[inline]
                fn serialize<S: serde::Serializer>(&self, serializer: S)
                    -> Result<S::Ok, S::Error> {
                    self.0.to_le_bytes().serialize(serializer)
                }"""), "Goldilocks")
    profile = body(pcs, "pub mod classical_profile", "")
    whir = body(pcs, "pub mod whir", "")
    matrix = body(body(pcs, "pub mod matrix_weighted", ""), "pub mod whir", "    ")
    a, b = "    ", "        "
    backends = ["Brakedown", "Polyfrim", "FragmentedPipfri", "PolyfrimDictionary",
                "FragmentedPipfriVirtual", "Whir"]
    variants(profile, "Backend", a, backends, True)
    variants(matrix, "InnerParams", b, ["Plain", "Lifted"], False)
    inner = body(matrix, r"enum InnerParams<F, E>", b)
    require(compact(inner) == compact("Plain(whir::Parameters<F, E>),"
                                      "Lifted(whir::LiftParameters<F, E>),"), "InnerParams")

    args = "(fixed : Bool) (x : V α)"
    return "\n\n".join([
        "def emitBackend : profile.Backend → Parts\n" + "\n".join(
            f"  | .{v} => [version {i}#u32]" for i, v in enumerate(backends)),
        *(emit(n, f"(x : profile.{n})", record(profile, n, a), profile_member)
          for n in ("Role", "Specification", "ClassicalProfile")),
        emit("Whir", args, record(whir, "Parameters", a), params_member("fixed")),
        emit("Lift", args, record(whir, "LiftParameters", a), params_member("fixed")),
        """def emitInner (x : V α) : Parts :=
  if x.tag = 0 then [version 0#u32] ++ emitWhir false (x.get 0)
  else [version 1#u32] ++ emitLift false (x.get 0)""",
        emit("Matrix", "(x : V α)", record(matrix, "Parameters", b), params_member("false")),
    ])
