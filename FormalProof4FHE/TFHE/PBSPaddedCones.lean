module
public import FormalProof4FHE.TFHE.PBSPaddedTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e a m p q : ℕ}

/-- Evaluate a gate in its own ancestor schedule. This covers the
actual output even if earlier unrelated gates have failed. -/
theorem split (v : Batch (n+1)) (h : Tilt.failure bits t d (o::os) v) :
    Tilt.failure bits t d os v ∨ Tilt.failure bits t d (Cone.schedule n os o) v := by
  obtain ⟨i,hi,hn⟩ := h
  cases i with
  | succ i => exact Or.inl ⟨i,Nat.lt_of_succ_lt_succ hi,hn⟩
  | zero =>
    obtain ⟨hl,hr⟩ := Cone.logic_pair bits os o
    obtain ⟨hu,hv⟩ := Cone.wires_pair bits v.1 v.2.1 v.2.2 t os o
    right
    refine ⟨0,by simp [Cone.schedule],?_⟩
    simpa only [Cone.schedule,Cone.gate_value,Cone.gate_logic,hl,hr,hu,hv] using hn

theorem cover {b : ℝ}
    (h : ∀ xs a ys, os = xs ++ a::ys →
      (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (Cone.schedule n ys a))) ≤ b) :
    F ≤ os.length * b := by
  induction os with
  | nil =>
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => by obtain ⟨_,hi,_⟩ := h;exact Nat.not_lt_zero _ hi
    simp [he]
  | cons a ps ih =>
    have hh := h [] a ps rfl
    have ht := ih (fun xs o ys h' => h (a::xs) o ys (by simp [h']))
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add ht hh).trans_eq ?_))
    · exact fun v hv => split t d bits ps a v hv
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]

def ancestors (n g : ℕ) (ps : List Op) :=
  ∀ xs a ys, ps = xs ++ a::ys → (Cone.distinct n (Cone.schedule n ys a)).length ≤ g

theorem each (H : Hybrid.Budget d p q) (hc : fits g e a m)
    (hg : ancestors n g os) {u : ℕ} (hu : (g:ℚ)*(1/2^e+1/2^p) ≤ 1/2^u) :
    F ≤ os.length * (1/2^u) :=
  cover t d bits rows os fun xs o ys he =>
    together t d bits rows _ H hc (hg xs o ys he) hu

theorem each1385 (h : ancestors n 1385 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      os.length * (1/2^40) :=
  cover t 55 bits rows os fun xs a ys he => joint55 t bits rows _ (h xs a ys he)

theorem each1356 (h : ancestors n 1356 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      os.length * (1/2^57) :=
  cover t 55 bits rows os fun xs a ys he => circuit55 t bits rows _ (h xs a ys he)

theorem each1134 (h : ancestors n 1134 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^136) :=
  cover t 48 bits rows os fun xs a ys he => once48 t bits rows _ (h xs a ys he)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
