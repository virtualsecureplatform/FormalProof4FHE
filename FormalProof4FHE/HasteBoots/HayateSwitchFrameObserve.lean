module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLinear

@[expose] public section
/-! Authentication and sparse values use the same sorted set of
columns. The opening returns only the requested values. No entries
outside this set are placed in the claim vector. -/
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


def format (a : Setup) (j : Fin 6) (base : Bool) : Replay.Format (P a j) :=
  if base then prime _ else sexticFmt _

def auth (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (root : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) : Slot a × Cursor :=
  match (format a j base).authenticate api op root ids with
  | none => (.flag false,s)
  | some keys => (.flag true,s.record keys)

def requested {p : Plan K} (ids : p.Draws) (y : p.Col → K) : List K :=
  ((picks ids).sort (· ≤ ·)).map y

def observed (a : Setup) (j : Fin 6) (op : Sparse) (ids : (P a j).Draws)
    (γ : Fin d → K) (base : Bool) : Slot a :=
  let fmt := format a j base
  if op.symbols.length = fmt.width * (Wire.positions ids).length then
    let y := fmt.observe op ids (Rust.takeN (P a j).d 0 (List.ofFn γ))
    .present (vector (requested (p := P a j) ids y)).cell
  else .absent

theorem observed_eq (x : Rust.Round) (ids : (P a j).Draws) (γ : Fin (P a j).d → K)
    (base : Bool) :
    observed a j x.opening ids γ base =
      if x.symbols.val.length = (format a j base).width * (Wire.positions ids).length then
        .present (vector (requested (p := P a j) ids
          ((format a j base).observe x.opening ids γ))).cell
      else .absent := by
  simp only [observed,Rust.Round.opening,List.length_map,take_ofFn]

def replies (t d : ℕ) (xs : List K) (l : Fin t) (r : Bits d) : K :=
  Rust.takeN (t*2^d) 0 xs (finProdFinEquiv (l,(bitIndex d).symm r))

def bundle (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws) : Bundle (Atom a) :=
  ⟨scalar v.value,points v.pts,.index j ids,vector (claimValues (v.sparse y) ids)⟩

def assemble (a : Setup) (j : Fin 6) (v z ans : Slot a) (γ : Fin d → K)
    (ids : (P a j).Draws) (y : Slot a) : Slot a :=
  let xs := elements ans
  let values := List.ofFn (collapse γ (replies (xs.length / 2^d) d xs)) ++ elements y
  .data 0 fun
    | 0 => v
    | 1 => z
    | 2 => .custom (.index j ids)
    | 3 => (vector values).cell
    | _ => .empty

theorem assemble_eq (x : Rust.Round) (v : View (P a j))
    (len : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (eq : v.answers = x.response (P a j)) (ids : (P a j).Draws) (y : (P a j).Col → K) :
    assemble a j (scalar v.value) (points v.pts).cell (fields x.answers.val).cell v.rows ids
      (vector (requested (p := P a j) ids y)).cell = (bundle v y ids).cell := by
  unfold assemble bundle claimValues View.sparse
  dsimp only
  rw [elements_fields,elements_vector,List.length_map,len,
    Nat.mul_div_cancel_left _ (by positivity),eq]
  rfl

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
