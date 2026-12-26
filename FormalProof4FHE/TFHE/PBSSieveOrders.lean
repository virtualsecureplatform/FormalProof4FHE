module
public import FormalProof4FHE.TFHE.PBSSieveBase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

local notation "J" => Cone.slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => Expansion.expr n (o::os) 0
local notation "E" => Expansion.code T

abbrev Price := List Op → Op → ℝ

def top (z : Price) : List Op → ℝ
  | [] => 0
  | a::l => z l a

def best (z : Price) (n : ℕ) (l : List Op) (a : Op) :=
  min (z l a) (min (top z (Cone.slice n (a::l) [0]).code)
    (top z (Expansion.code (Expansion.expr n (a::l) 0))))

variable (z : Price)

theorem top_pos (h : ∀ l a, 0 ≤ z l a) :
    0 ≤ top z os := by cases os <;> simp only [top,le_refl,h]

theorem best_pos (h : ∀ l a, 0 ≤ z l a) :
    0 ≤ best z n os o :=
  le_min (h _ _) (le_min (top_pos _ _ h) (top_pos _ _ h))

theorem top_mono {w : Price} (h : ∀ l a, z l a ≤ w l a) :
    top z os ≤ top w os := by cases os <;> simp only [top,le_refl,h]

theorem best_mono {w : Price} (h : ∀ l a, z l a ≤ w l a) :
    best z n os o ≤ best w n os o :=
  min_le_min (h _ _) (min_le_min (top_mono _ _ h) (top_mono _ _ h))

def upper (c : ℝ) :=
  ∀ l a, (F) (a::l) ≤ (F) l + c + z l a

variable {c : ℝ}

theorem on_slice (hc : 0 ≤ c) (hz : ∀ l a, 0 ≤ z l a) (h : upper bits t d rows z c) :
    (F) (o::os) ≤ (F) os + c + top z C := by
  refine Rooted.transfer P (Set.ofPred (Tilt.failure bits t d (o::os)))
    (Set.ofPred (Tilt.failure bits t d os)) (Set.ofPred (Tilt.failure bits t d (J).code))
    (Set.ofPred (Tilt.failure bits t d C)) (fun v hv => Rooted.taken bits t d os o v hv)
    (fun v hv => Rooted.before bits t d os o v hv) ?_
  rw [Rooted.root,Cone.includeGate]
  split
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hc) (top_pos _ _ hz)
  exact h _ _

theorem on_expr (h : upper bits t d rows z c) :
    (F) (o::os) ≤ (F) os + c + top z E := by
  have hn := Expansion.nonempty T (Expansion.positive os o n)
  cases he : E with
  | nil => rw [he] at hn;contradiction
  | cons a l =>
    refine Rooted.transfer P (Set.ofPred (Tilt.failure bits t d (o::os)))
      (Set.ofPred (Tilt.failure bits t d os)) (Set.ofPred (Tilt.failure bits t d l))
      (Set.ofPred (Tilt.failure bits t d E)) (fun v hv => Expansion.transfer bits t d os o v hv)
      (fun v hv => Expansion.preceding bits t d os o a l he v hv) ?_
    rw [he]
    exact h _ _

theorem least (hc : 0 ≤ c) (hz : ∀ l a, 0 ≤ z l a) (h : upper bits t d rows z c) :
    (F) (o::os) ≤ (F) os + c + best z n os o := by
  unfold best
  rw [add_min,add_min]
  exact le_min (h _ _) (le_min (on_slice bits t d rows os o z hc hz h)
    (on_expr bits t d rows os o z h))
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
