module
public import FormalProof4FHE.TFHE.PBSChargeFee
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

theorem restrictedWith {c : ℝ} (H : Charge.Fee d c) {x : ℝ} (hx : 0 ≤ x)
    (hk : (P).real (Set.ofPred (Fiber.broke bits t C)) ≤ x) :
    (P).real (F C) ≤ (P).real (F (J).code) + c + x := by
  rw [root,includeGate] at hk ⊢
  split at hk
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right H.nonneg) hx
  exact H.last bits t rows _ _ hk

theorem restricted (H : Hybrid.Budget d p q) {x : ℝ} (hx : 0 ≤ x)
    (hk : (P).real (Set.ofPred (Fiber.broke bits t C)) ≤ x) :
    (P).real (F C) ≤ (P).real (F (J).code) + 1/2^p + x :=
  restrictedWith bits t d rows os o (Charge.hybrid H) hx hk

theorem transfer {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B E D : Set α)
    (h₁ : A ⊆ B ∪ D) (h₂ : E ⊆ B ∩ D) {x y : ℝ} (h₃ : μ.real D ≤ μ.real E + x + y) :
    μ.real A ≤ μ.real B + x + y := by
  have hh := add_le_add (measureReal_mono (μ := μ) h₁) (measureReal_mono (μ := μ) h₂)
  rw [measureReal_union_add_inter (Set.to_countable D).measurableSet] at hh
  linarith only [h₃,hh]

/-- Charge the probability of a *new* failing output. Only the
rank calculation traverses the ancestors. -/
theorem incrementWith {c : ℝ} (H : Charge.Fee d c) {x : ℝ} (hx : 0 ≤ x)
    (hk : (P).real (Set.ofPred (Fiber.broke bits t C)) ≤ x) :
    (P).real (F (o::os)) ≤ (P).real (F os) + c + x :=
  transfer P (F (o::os)) (F os) (F (J).code) (F C)
    (fun v hv => taken bits t d os o v hv) (fun v hv => before bits t d os o v hv)
    (restrictedWith bits t d rows os o H hx hk)

theorem increment (H : Hybrid.Budget d p q) {x : ℝ} (hx : 0 ≤ x)
    (hk : (P).real (Set.ofPred (Fiber.broke bits t C)) ≤ x) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + x :=
  incrementWith bits t d rows os o (Charge.hybrid H) hx hk

theorem stepWith {c : ℝ} (H : Charge.Fee d c) (hc : FanIn.Rule b r e m)
    (ha : (C).length + 1 ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + c + (C).length * (1/2^e) := by
  obtain ⟨hc',hu,_⟩ := properties n (o::os) [0]
  have hh := regular n _ _ hu
  refine incrementWith bits t d rows os o H (by positivity) ?_
  exact FanIn.orderly t bits rows _ hc'.2.1 (fun a ha' => (hh a ha').trans ha) hc

theorem step (H : Hybrid.Budget d p q) (hc : FanIn.Rule b r e m)
    (ha : (C).length + 1 ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + (C).length * (1/2^e) :=
  stepWith bits t d rows os o (Charge.hybrid H) hc ha
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
