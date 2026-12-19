module
public import FormalProof4FHE.TFHE.PBSBackwardSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

def fits (d : ℕ) (k : Key) (z : Frame) (i : Bool) :=
  Aggregate.close (secret k.1) d (Merge.result t k z) i

def allowed (d : ℕ) (k : Key) (z : Frame) :=
  ActiveKey (secret k.1) ∧ ∃ i, fits t d k z i

def bad (d : ℕ) (k : Key) (z : Frame) :=
  ActiveKey (secret k.1) ∧ ∃ i, fits t d k z i ∧
    ¬ fits t d k (advanceState t k z) (Gate.nand.truth i i)

def danger (d : ℕ) := reach (advanceState t) (bad t d) (allowed t d)

theorem truth (hd : 42 ≤ d) {k : Key} {z : Frame} {i j : Bool}
    (hi : fits t d k z i) (hj : fits t d k z j) : i = j :=
  ((Profile.word hd _ _ _).mpr hi).1.symm.trans ((Profile.word hd _ _ _).mpr hj).1

theorem bad_iff (hd : 42 ≤ d) {k : Key} {x : Inputs 1} {i : ℕ}
    (ha : ActiveKey (secret k.1)) (hi : good t b d k x i) :
    bad t d k (state t b i k x) ↔ ¬ good t b d k x (i+1) := by
  rw [good,Merge.transition,Merge.intended_next]
  constructor
  · rintro ⟨_,j,hj,hf⟩
    rw [truth t hd hj (show fits t d k (state t b i k x) (intended b i) from hi)] at hf
    exact hf
  exact fun hf => ⟨ha,intended b i,hi,hf⟩

theorem one (hd : 42 ≤ d) (h : Mixed.witness d e) :
    mass μ (bad t d) ≤ 2 * (1/2^e) := by
  rw [from_keys,two_mul]
  refine le_trans ?_ (add_le_add (h.2 rows t false) (h.2 rows t true))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ =>
    (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rintro k ⟨ha,i,hi,hf⟩
  have hl := Radius.shrink (by decide : 0 < 42) hd hi
  cases i
  · exact Or.inl ⟨ha,hl,hl,hf⟩
  exact Or.inr ⟨ha,hl,hl,hf⟩
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
