module
public import FormalProof4FHE.TFHE.PBSRootedIncrement
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)
variable {p q e b m r : ℕ}

/-- A sufficient bound on the number of gates of one requested output.
The choice of graph estimate may vary with the length and exponent. -/
def Plan (a b : ℕ) :=
  ∀ g e : ℕ, g + a*e ≤ b → ∃ c r m, g+1 ≤ c ∧ FanIn.Rule c r e m

theorem tent : Plan 3 2118 :=
  fun g _ h => ⟨g+1,33,0,le_rfl,FanIn.from_tent (by omega)⟩

variable {a g : ℕ}

theorem billWith {c : ℝ} (H : Charge.Fee d c) (hp : Plan a b)
    (hg : (C).length ≤ g) (he : g+a*e ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + c + g * (1/2^e) := by
  obtain ⟨c,r,m,hu,hc⟩ := hp g e he
  exact (stepWith bits t d rows os o H hc ((Nat.succ_le_succ hg).trans hu)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity)))

theorem bill (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hg : (C).length ≤ g) (he : g+a*e ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + g * (1/2^e) :=
  billWith bits t d rows os o (Charge.hybrid H) hp hg he

theorem prefix_priceWith {c : ℝ} (H : Charge.Fee d c) (hp : Plan a b)
    (he : (o::os).length+a*e ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + c + (o::os).length * (1/2^e) :=
  billWith bits t d rows os o H hp (properties n (o::os) [0]).2.2 he

theorem prefix_price (H : Hybrid.Budget d p q) (hp : Plan a b)
    (he : (o::os).length+a*e ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + (o::os).length * (1/2^e) :=
  prefix_priceWith bits t d rows os o (Charge.hybrid H) hp he

theorem base :
    (P).real (F []) = 0 := by
  have he : Set.ofPred (Tilt.failure bits t d []) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun _ h => ?_
    obtain ⟨_,hi,_⟩ := h
    exact Nat.not_lt_zero _ hi
  simp only [he,measureReal_empty]

def fits (n g : ℕ) : List Op → Prop
  | [] => True
  | o::os => fits n g os ∧ (slice n (o::os) [0]).code.length ≤ g

theorem ancestorsWith {c : ℝ} (H : Charge.Fee d c) (hp : Plan a b)
    (hg : fits n g os) (he : g+a*e ≤ b) :
    (P).real (F os) ≤ os.length * (c + g * (1/2^e)) := by
  induction os with
  | nil => simp [base bits t d rows]
  | cons o ps ih =>
    refine (billWith bits t d rows ps o H hp hg.2 he).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_assoc]
    exact add_le_add (ih hg.1) le_rfl

theorem ancestors (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hg : fits n g os) (he : g+a*e ≤ b) :
    (P).real (F os) ≤ os.length * (1/2^p + g * (1/2^e)) :=
  ancestorsWith bits t d rows os (Charge.hybrid H) hp hg he
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
