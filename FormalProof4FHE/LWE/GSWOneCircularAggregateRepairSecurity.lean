import FormalProof4FHE.LWE.GSWOneCircularAggregateRepairChoice

/-! # Paying for shared aggregate coefficients in a marked table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AggregateRepair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open FirstMask (draw)

open SeedTransform (Maps Built Admissible)

open SeedRepair (Often)

open IncidentRepair (Labels Visible)
open ExactFamily (limit)

open IncidentRepair (Partial)

open ProjectedTags (phase)
open IncidentRepair (Pays contribution)
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "R₀" => rounds k
local notation "I" => Fin (aux k)
local notation "Tags" => Fin (Nat.choose (aux k) 2) → Option Bool
local notation "Coeff" => Fin (Nat.choose (aux k) 2 + 1)

variable {r : ℕ}

def total (D : Fin r → Tr) (u : Fin r → Coeff) : Tr :=
  (∑ i, (u i).val • (D i).1, ∑ i, (u i).val • (D i).2)

def residual (D : Fin r → Tr) (u : Fin r → Coeff) (s : Ks) : Ys :=
  ∑ i, (u i).val • phase s (D i)

theorem sum_eq (D : Fin r → Tr) (u : Fin r → Coeff) (s : Ks) :
    residual k D u s = phase s (total k D u) := by
  simp only [residual,total,ProjectedTags.phase,smul_sub,Finset.sum_sub_distrib,vecMul_sum,vecMul_smul]

def Defect (z : ℕ) (D : Fin r → Tr) (Z : Tr → Tr) (L : Tr → Tags) (X : Tr) :=
  ∃ (u : Fin r → Coeff) (U : Finset I) (s : Ks) (f : Ys),
    U.card ≤ PrecisionBudget.span k * z ∧ Pays k (L X) s U ∧
    (∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) ∧
    draw s (f + contribution k (L X) s - residual k D u s) (Z X).1 = Z X

theorem paid {z : ℕ} {D : Fin r → Tr} {Z : Tr → Tr} {L : Tr → Tags} {X : Tr}
    (h : Defect k z D Z L X) :
    ∃ u : Fin r → Coeff, Partial k z (moveBy k Z (total k D u)) L X := by
  obtain ⟨u,U,s,f,hU,hu,hf,he⟩ := h
  refine ⟨u,U,s,f,hU,hu,hf,Prod.ext rfl ?_⟩
  have hy := congrArg Prod.snd he
  simp only [draw,moveBy,Prod.fst_add,Prod.snd_add,vecMul_add,sum_eq,ProjectedTags.phase] at hy ⊢
  rw [← hy]
  abel

theorem count_choices (z : ℕ) (hr : r ≤ limit z k) (hh : 1 ≤ R₀) :
    Fintype.card (Fin r → Coeff) ≤ ((Polynomial.X+1 : Polynomial ℕ)^(2*z)).eval k := by
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by omega) hr).trans (ErrorHints.paths z k hh)

end

section

variable {r : ℕ → ℕ}
variable (Z : Maps) (L : Labels) (D : ∀ i, Fin (r i) → IntervalTriangle.Table i)

theorem family (hl : OuterLWE.Secure FreeSet.index aux)
    (ha : Admissible Z) {P Q : Polynomial ℕ} (hb : Built Z P) (hv : Visible L Q)
    {y : ℕ} (hr : ∀ᶠ i in atTop, r i ≤ limit y i)
    {z : ℕ} (ho : Often (fun i ↦ Defect i z (D i) (Z i) (L i))) :
    Operational.Reusable noise ∧ Full := by
  refine menu Z L (fun i ↦ total i (D i)) hl ha hb hv
    (C := (Polynomial.X+1)^(2*y)) ?_ (z := z) ?_
  · filter_upwards [hr,SeedMenu.ready] with i hi he
    exact count_choices i y hi (le_trans (by decide : 1 ≤ 3) he.1)
  obtain ⟨C,hC⟩ := ho
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  refine hi.trans (mul_le_mul_of_nonneg_left (UniversalShuffle.integrate _ ?_)
    (Nat.cast_nonneg _))
  intro X
  split
  · rw [ite_eq_left (show Works Z L (fun j ↦ total j (D j)) z i X from paid i ‹_›)]
  split <;> norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.AggregateRepair
