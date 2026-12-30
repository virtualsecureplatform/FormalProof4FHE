import FormalProof4FHE.LWE.GSWOneCircularSparsePhaseRepair

/-! # An accuracy criterion allowing a growing number of incorrect columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparsePhase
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

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PhaseBatch (success)

open OnePairPhase (table Cost)
open ExactFamily (limit)

/-! ## One fixed choice of corrections suffices -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "D" => WideCenter.room k
local notation "I" => Fin (aux k)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "ListOf" r:arg => Fin r → Option (Fin (Nat.choose (aux k) 2) × Bool)

theorem best (r : ℕ) (he : B ≤ D) {i j : I} (h : i < j) (U : Map)
    (hu : 2 * ((n:ℝ) * OnePairPhase.error k i j U) ≤ (r:ℝ)+1) :
    ∃ y : ListOf r, 1 ≤ (2 * (Fintype.card (ListOf r) : ℝ)) *
      success k (replace k y ∘ table k h U) := by
  let F := fun y : ListOf r ↦ success k (replace k y ∘ table k h U)
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  have ht : ∑ i, F i ≤ Fintype.card (ListOf r) * F y := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) hy
  have hh : (r:ℝ)+1 ≤ 2 * ((r:ℝ)+1) * ∑ i, F i := by
    unfold F
    linarith only [total k h U r he,hu]
  refine ⟨y,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (r:ℝ)+1)
  rw [mul_one]
  refine hh.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  unfold F
  ring

theorem positions (z : ℕ) (hr : 1 ≤ rounds k) :
    Fintype.card (ListOf (limit z k)) ≤ (k+1)^(4*z) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  have hh : n*2+1 ≤ (n+1)^2 := by nlinarith
  refine (Nat.pow_le_pow_left hh (limit z k)).trans ?_
  rw [← pow_mul,mul_comm 2 (limit z k),pow_mul,show 4*z = 2*z*2 by ring,pow_mul]
  exact Nat.pow_le_pow_left (ErrorHints.paths z k hr) _

theorem gates {G : Tr → Tr} {u r : ℕ} (hg : BatchSize W w G u) (y : ListOf r) :
    BatchSize W w (replace k y ∘ G) u := by
  constructor
  · intro i c
    cases he : decode y c with
    | none =>
      simpa only [Function.comp_apply,replace,Matrix.of_apply,he,↓reduceIte] using! hg.mask i c
    | some x =>
      simp only [Function.comp_apply,replace,Matrix.of_apply,he,reduceCtorEq,↓reduceIte]
      exact (constant 0).budget (Nat.zero_le _)
  intro c
  cases he : decode y c with
  | none => simpa only [Function.comp_apply,replace,he] using! hg.body c
  | some x =>
    simp only [Function.comp_apply,replace,he]
    exact (constant (signal k x)).budget (Nat.zero_le _)

end

/-! ## Full security from a one-pair approximation with sparse errors -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "W" => IntervalTriangle.signals k
local notation "D" => WideCenter.room k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "I" => Fin (aux k)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def Enough (z r : ℕ) :=
  ∃ (i j : I) (U : Map), i < j ∧ Cost k U r ∧
    2 * ((n:ℝ) * OnePairPhase.error k i j U) ≤ (limit z k : ℝ)+1

theorem witness (z : ℕ) (P : Polynomial ℕ) :
    ∃ V : Tr → Tr, Builds W (pull V W) ((OnePairPhase.size P).eval k) ∧
      (B ≤ D → 1 ≤ rounds k → Enough k z (P.eval k) →
        1 ≤ ((2*((k+1)^(4*z)):ℕ):ℝ)*success k V) := by
  by_cases h : B ≤ D ∧ 1 ≤ rounds k ∧ Enough k z (P.eval k)
  · obtain ⟨he,hr,i,j,U,hi,hu,hm⟩ := h
    obtain ⟨y,hy⟩ := best k _ he hi U hm
    refine ⟨replace k y ∘ table k hi U,?_,fun _ _ _ ↦ hy.trans ?_⟩
    · rw [OnePairPhase.size,Polynomial.eval_mul]
      exact (bundle (gates k (OnePairPhase.gates k hi hu) y)).budget (OnePairPhase.work k _)
    refine mul_le_mul_of_nonneg_right ?_ (by
      apply Finset.expect_nonneg
      intro s _
      refine Finset.sum_nonneg fun X _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      simp only [PhaseBatch.mark]
      split <;> norm_num)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast positions k z hr) (by norm_num)
  obtain ⟨V,hv,_⟩ := OnePairPhase.witness k P
  exact ⟨V,hv,fun he hr hu ↦ False.elim (h ⟨he,hr,hu⟩)⟩

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Enough i z (P.eval i)) : Operational.Reusable noise ∧ Full := by
  choose U hu hv using fun i ↦ witness i z P
  refine PhaseBatch.family hl (U := U) (C := OnePairPhase.size P) hu
    ⟨2*(Polynomial.X+1)^(4*z),?_⟩
  filter_upwards [hs,WideCenter.plenty,FreeSet.growing.eventually (eventually_ge_atTop 1)]
    with i hi hp hr
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact hv i (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (WideCenter.enough i hp)) hr hi

end

end FormalProof4FHE.LWE.GSWOneCircular.SparsePhase
