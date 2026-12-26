module
public import FormalProof4FHE.TFHE.PBSFrontierShape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

def Price.valid (a : Price) (u : ℕ) (c : ℚ) :=
  a.ok ∧ c + a.fee ≤ 1/2^u

/-- Either of the two orders may be used for each output. -/
def checked (n : ℕ) (u : ℕ) (c : ℚ) (ps : List Op) :=
  ∃ a : Price, a.valid u c ∧ someOrder a n ps

theorem allows {a : Price} {c : ℚ} (ha : a.valid u c) {l : List Op}
    (hs : someOrder a n l) : checked n u c l := ⟨a,ha,hs⟩

theorem advance {c : ℚ} (H : Charge.Fee d c) (hs : checked n u c (o::os)) :
    (F) (o::os) ≤ (F) os + 1/2^u := by
  obtain ⟨a,ha,h⟩ := hs
  have he := (Rat.cast_le (K := ℝ)).mpr ha.2
  push_cast at he
  exact cheap bits t d rows os o H ha.1 h he

def allRead (n u : ℕ) (c : ℚ) : List Op → Prop
  | [] => True
  | z::l => checked n u c (z::l) ∧ allRead n u c l

theorem outputs {c : ℚ} (H : Charge.Fee d c) (hs : allRead n u c os) :
    (F) os ≤ os.length * (1/2^u) := by
  induction os with
  | nil => simp [Rooted.base bits t d rows]
  | cons a l ih =>
    refine (advance bits t d rows l a H hs.1).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih hs.2) le_rfl

theorem distinct {c : ℚ} (H : Charge.Fee d c) (hs : allRead n u c (Cone.distinct n os)) :
    (F) os ≤ (Cone.distinct n os).length * (1/2^u) :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans (outputs bits t d rows _ H hs)

theorem relaxing {c c' : ℚ} (h : c' ≤ c) (hc : checked n u c os) : checked n u c' os := by
  obtain ⟨a,⟨ha,hb⟩,hs⟩ := hc
  exact ⟨a,⟨ha,(add_le_add h le_rfl).trans hb⟩,hs⟩

theorem from_count {a : Price} {c : ℚ} (ha : a.valid u c) {l : List Op}
    (hb : (Cone.slice n l [0]).code.length ≤ a.length)
    (hl : (Cone.slice n l [0]).code.length+1 ≤ a.room) :
    checked n u c l := by
  refine allows ha (Or.inl (Or.inl ⟨hb,regular _ ?_⟩))
  intro j hj
  exact (Rooted.regular n _ _ (Rooted.properties n l [0]).2.1 j hj).trans hl
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
