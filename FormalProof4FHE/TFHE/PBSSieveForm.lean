module
public import FormalProof4FHE.TFHE.PBSSieveCore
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

open Expansion (pool nodes expr front)
variable (y : Expansion.Term n)

theorem pool_le (i : ℕ) :
    (pool (expr n os i)).card ≤ os.length := by
  have hs : pool (expr n os i) ⊆ (Finset.range os.length).image (expr n os) := by
    intro a ha
    obtain ⟨j,hj,he⟩ := Expansion.present os a i (List.mem_toFinset.mp ha)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,he⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (Finset.card_range _).le)

def residual :=
  Expansion.normalized y ∧
  12 < Expansion.depth y ∧ 4138 < (nodes y).length ∧
  (pool y).card < 2^40 ∧
  ∀ a : Frontier.Price, a.valid 40 (1/2^50) → ¬a.accepts n (Expansion.code y)

theorem residual_of_open (h : openGate n (o::os)) : residual T := by
  have hh := requirements os o h
  have ht := Expansion.shape n (o::os) 0
  exact ⟨ht.1,hh.2.2.1.trans_eq ht.2.symm,hh.2.2.2.1,
    lt_of_le_of_lt (pool_le _ 0) hh.2.1,
    fun a ha hv => h.2 ⟨a,ha,Or.inr hv⟩⟩

theorem wide_or_long (h : residual y) :
    (5117 < (pool y).card ∨ 1865 < (front y).card) ∧
    (5111 < (pool y).card ∨ 1876 < (front y).card) := by
  have he := Expansion.code_length y
  constructor
  · refine or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hf => ?_
    apply h.2.2.2.2 _ Frontier.path_ok
    exact Or.inl ⟨he.trans_le (le_of_not_gt hl),Frontier.tapered _ (Expansion.tapered y _ hf)⟩
  refine or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hf => ?_
  apply h.2.2.2.2 _ Frontier.wide_ok
  exact Or.inl ⟨he.trans_le (le_of_not_gt hl),Frontier.tapered _ (Expansion.tapered y _ hf)⟩

def term_estimate (p q : ℕ) :=
  ∀ f : Expansion.Term n, residual f → ∀ l a, Expansion.code f = a::l →
    moderate bits t d rows l a p q

theorem on_terms (h : term_estimate bits t d rows p q) (ho : openGate n (o::os)) :
    best (collision bits t d rows p q 41) n os o ≤ 1/2^41 := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  cases he : E with
  | nil => rw [top];positivity
  | cons a l => exact price bits t d rows l a (h T (residual_of_open os o ho) l a he)

theorem terms (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : term_estimate bits t d rows p q) : Hybrid.goal t d bits rows := by
  intro ps
  refine (measureReal_mono (Profile.compact bits t H.low ps)).trans ?_
  refine small_gap bits t d rows _ H hp hu (each _ _ ?_)
  exact fun l a ho => on_terms bits t d rows l a h ho
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
