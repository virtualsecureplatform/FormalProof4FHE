module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordBytes
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameModel

@[expose] public section
/-! Load the setup tag and the immutable prepared weight slice.
The initial log records setup and weight preparation. Tape::start then
hashes only the root, the direct or chunked binding and the targets. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def digest (h : Digest) : Slot a := .custom (.digest h)

def preparedDigest : Option Digest → Slot a
  | none => .absent
  | some d => .present (digest d)

def keyInput (rest : SetupTail) (arg : Rust.Public) :=
  setupInput arg.role (rest arg.role)

def weights (arg : Rust.Public) := (arg.weights.map value).map sextic

def inputs (api : Backend) (rest : SetupTail) (arg : Rust.Public) : Payload (Atom a) where
  extension := scalar ∘ value
  digest := digest
  opening x := .custom (.opening (Serialize.opening x))
  tag := digest (api.hash (keyInput rest arg))
  prepared := preparedDigest (prepare api.hash arg.mode (weights arg)).digest
  plan := planSlots a

def initial (api : Backend) (rest : SetupTail) (arg : Rust.Public) : Cursor :=
  let key := keyInput rest arg
  let xs := weights arg
  let extra := match arg.mode with
    | .direct => []
    | .chunked => blocks xs ++ [Wire.vector api.hash xs]
  ⟨api.hash key,key::extra,[]⟩

def start (api : Backend) (params root w v : Slot a) (h : Cursor) : Option (Slot a × Cursor) := do
  let .custom (.digest tag) := params.field 1 | none
  let .custom (.digest r) := root | none
  let s := { h with state := tag }.feed api.hash [⟨0,List.ofFn r⟩]
  let bind ← match w.field 1 with
    | .data 0 _ => some (fieldFrame 1 (elements (w.field 0)))
    | .data 1 get =>
      match get 0 with
      | .custom (.digest d) => some (⟨13,List.ofFn d⟩ : Frame)
      | _ => none
    | _ => none
  pure (tape,s.feed api.hash [bind,fieldFrame 2 (elements v)])

theorem start_eq (api : Backend) (rest : SetupTail) (arg : Rust.Public) (pf : Rust.Proof) :
    let b := load arg pf (inputs (a := a) api rest arg)
    start api (setup b) b.root (prepared b) b.targets.cell (initial api rest arg) =
      some (tape,Rust.beginAt api rest arg) := by
  change start api (.pair _ (digest (a := a) (api.hash (keyInput rest arg)))) (digest arg.root)
    (.pair (fields arg.weights).cell
      (preparedDigest (prepare api.hash arg.mode (weights arg)).digest))
    (fields arg.targets).cell (initial api rest arg) = _
  cases arg with | mk role mode root ws ts =>
    cases mode <;>
      simp only [start,Cell.field,Cell.pair,digest,preparedDigest,prepare,Cell.present,Cell.absent,
        elements_fields,Nat.one_ne_zero,↓reduceIte,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def,
        Cursor.feed,initial,weights,Rust.beginAt,Statement.start,Statement.last,Statement.state,
        Statement.prior,Statement.first,Statement.inputs,trace,absorb,Prepared.absorb,chronological,
        keyInput,fieldFrame,List.cons_append,List.append_assoc,List.nil_append]

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
