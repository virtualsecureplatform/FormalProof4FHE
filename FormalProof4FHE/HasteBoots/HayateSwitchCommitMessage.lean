module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitCells
public import FormalProof4FHE.HasteBoots.HayateSwitchVecOriginal
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitEncode
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitRows

@[expose] public section
/-! The committed message can contain any u64 representatives. Chunking
is row-major with the same least-significant-bit indexing as the
verifier statement. The plan key selects a member of the setup used
by the extracted encoder. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Rows
open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw baseValue)

abbrev width (i : Fin 6) := 2^HayateSwitch.depth i

def word (x : Raw) : V := .word x.val
def original (msg : List Raw) : Store := fun i => word (msg[i]?.getD 0)

def readWord : V → Goldilocks
  | .word n => (n : Goldilocks)
  | _ => 0

def row (i : Fin 6) (msg : List Raw) (r : Fin (width i)) (j : Fin (stage i).K) :=
  Rust.source i msg j (bitIndex _ r)

def readRow (n : ℕ) (v : Store) := List.ofFn fun j : Fin n => readWord (v j.val)

theorem row_eq (i : Fin 6) (msg : List Raw) (r : Fin (width i))
    (h : msg.length = width i * (stage i).K) :
    readRow (stage i).K (crop (stage i).K (fun j => original msg (r.val * (stage i).K+j))) =
      List.ofFn (row i msg r) := by
  apply congrArg List.ofFn
  funext j
  obtain ⟨u,h1,h2⟩ := Rust.source_index msg i r j h
  rw [crop_eq _ j.isLt,original,h1,Option.getD_some]
  exact h2.symm

def matrix {w : ℕ} (n : ℕ) (c : ℕ → Column w) : Store := crop w fun r =>
  if h : r < w then array n fun j => word (c j ⟨r,h⟩) else .empty

theorem matrix_eq {w : ℕ} (n : ℕ) (c : ℕ → Column w) {r : ℕ} (hr : r < w) :
    matrix n c r = array n (fun j => word (c j ⟨r,hr⟩)) := by
  rw [matrix,crop_eq _ hr,dite_eq_left hr]

def planCells (i : Fin 6) : Store
  | 1 => .word (stage i).N
  | 4 => .word i.val
  | _ => .empty

def layer (a : Setup) (i : Fin 6) : V :=
  let s := Model.stageAt a i
  Layer.cell (X := Data) ⟨s.width,s.rows,s.samples,s.draws,planCells i⟩

def codeword (n : ℕ) (v : Fin n → Goldilocks) : V :=
  array n fun j => if hj : j < n then word (gold (v ⟨j,hj⟩)) else .empty

def encodeAt (a : Setup) (i : Fin 6) (n : ℕ) (v : Store) : Option V := do
  let e := encoding (E := K) liveRoots a i
  let ys ← Orbit.encode (Model.P a i) e (readRow n v)
  pure (codeword (stage i).N ys)

def encode (a : Setup) (p v : V) : Option V := do
  let .word key := p.field 4 | none
  let .vector n xs := v | none
  if h : key < 6 then encodeAt a ⟨key,h⟩ n xs else none

theorem encode_eq (a : Setup) (i : Fin 6) (msg : List Raw) (r : Fin (width i))
    (h : msg.length = width i * (stage i).K) :
    encode a ((layer a i).field 0)
      (slice (original msg) (r.val * (stage i).K) (stage i).K) =
      some (matrix (stage i).N (Honest.columns a i (Rust.source i msg)) r.val) := by
  let k := (stage i).K
  change (if hk : i.val < 6 then
      encodeAt a ⟨i.val,hk⟩ k (crop k (fun j => original msg (r.val*k+j))) else none) = _
  rw [dite_eq_left i.isLt,encodeAt,row_eq i msg r h]
  have correct := Orbit.encode_law (Orbit.stage_fits a i) (Dif.stage_supported i)
  erw [correct (row i msg r),matrix_eq _ _ r.isLt]
  change some (codeword _ _) = _
  apply congrArg some
  apply array_congr
  intro j hj
  simp only [dite_eq_left hj,Honest.columns,Nat.mod_eq_of_lt hj]
  rfl

end Rows

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
