import FormalProof4FHE.LWE.GSWOneCircularGridExposureSecurity

/-! # Integral interpolation on a translated grid -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridLift

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)
open GridMoments (monomial character moment sign mass bit)
open AffineRelations (point)
open ParityGrid (seed encode)

/-! ## Integer interpolation at every Boolean monomial -/

section

variable {t : ℕ} {A : Type}
local notation "Cell" => Finset (Fin t)

noncomputable def transform (x : A → Bits t) : (A →₀ ℤ) →ₗ[ℤ] (Cell → ℤ) :=
  linearCombination ℤ (fun a ↦ monomial (x a))

theorem value (x : A → Bits t) (z : A →₀ ℤ) (T : Cell) :
    transform x z T = moment z x T := by
  simp only [transform,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,moment,mass]

def mask (U : Cell) : Bits t := fun i ↦ decide (i ∈ U)

theorem indicator (U T : Cell) : monomial (mask U) T = if T ⊆ U then 1 else 0 := by
  unfold monomial
  split
  · rename_i h
    exact Finset.prod_eq_one fun i hi ↦ by simp [GridMoments.bit,mask,h hi]
  rename_i h
  obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
  exact Finset.prod_eq_zero hi (by simp [GridMoments.bit,mask,hj])

theorem triangle (U : Cell) :
    monomial (mask U) = ∑ T ∈ U.powerset, (Pi.single T (1:ℤ) : Cell → ℤ) := by
  funext V
  simp [Finset.sum_apply,Pi.single_apply,indicator]

variable (x : A → Bits t) (hx : Function.Surjective x)
include hx

theorem unit_mem (U : Cell) :
    (Pi.single U (1:ℤ) : Cell → ℤ) ∈ LinearMap.range (transform x) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hU : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl U)
    have ht : monomial (mask U) ∈ LinearMap.range (transform x) := by
      obtain ⟨a,ha⟩ := hx (mask U)
      exact ⟨Finsupp.single a 1,by simp [transform,ha]⟩
    rw [triangle,← Finset.add_sum_erase _ _ hU] at ht
    apply (Submodule.add_mem_iff_left _ _).mp ht
    refine Submodule.sum_mem _ fun T hT ↦ ih T ?_
    obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp hT
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub,hne⟩

theorem prescribe (M : Cell → ℤ) : ∃ z : A →₀ ℤ, ∀ T, moment z x T = M T := by
  have he : M = ∑ U : Cell, M U • (Pi.single U (1:ℤ) : Cell → ℤ) := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  have hm : M ∈ LinearMap.range (transform x) := by
    rw [he]
    exact Submodule.sum_mem _ fun U _ ↦ Submodule.smul_mem _ _ (unit_mem x hx U)
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,fun T ↦ (value x z T).symm.trans (congrFun hz T)⟩

end

/-! ## Integer relations realize every family of higher moments -/

section

variable {n t a : ℕ} (ι : Layout n t (a+2)) (l : Bits n)
local notation "Cell" => Finset (Fin t)
local notation "C" => Subtype (ParityGrid.belongs ι l)
local notation "source" => (fun y : C ↦ seed ι l (Subtype.val y))
local notation "features" => (fun y : C ↦ terms (Subtype.val y))

theorem onto : Function.Surjective source := by
  intro x
  exact ⟨⟨encode ι l x,x,rfl⟩,GridRank.injective ι l
    (ParityGrid.decode ι l (encode ι l x) ⟨x,rfl⟩)⟩

theorem short {z : C →₀ ℤ} (h : ∀ U : Cell, U.card ≤ a+2 → moment z source U = 0)
    (U : Cell) (hU : U.card ≤ a+2) :
    mass z (fun y ↦ character (seed ι l y.val) U) = 0 := by
  simp_rw [GridMoments.expand]
  rw [GridMoments.integrate]
  refine Finset.sum_eq_zero fun T ht ↦ ?_
  rw [GridMoments.scale]
  exact mul_eq_zero_of_right _ (h T ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hU))

theorem on_bit {z : C →₀ ℤ} (h : ∀ U : Cell, U.card ≤ a+2 → moment z source U = 0)
    (i : Fin n) : mass z (fun y ↦ sign (y.val i)) = 0 := by
  let w := ParityGrid.word ι i
  have hw : (GridMoments.indices w).card ≤ a+2 :=
    (GridMoments.size _).trans (GridMoments.length_le ι i)
  have he (y : C) :
      sign (y.val i) = sign (l i) * character (seed ι l y.val) (GridMoments.indices w) := by
    rw [← GridMoments.evaluate,← ParityGrid.entry,
      ParityGrid.code_eq ι l _ y.property,GridMoments.xor]
    cases l i <;> simp [sign,GridMoments.bit]
  simp_rw [he]
  rw [GridMoments.scale,short ι l h _ hw,mul_zero]

theorem criterion (z : C →₀ ℤ) :
    IsRelation features z ↔ ∀ U : Cell, U.card ≤ a+2 → moment z source U = 0 := by
  constructor
  · intro hz
    exact GridMoments.low_zero _ _ (GridMoments.low ι l (fun y : C ↦ y.property) hz)
  intro h
  have ht : (∑ y ∈ z.support, z y) = 0 := by
    simpa [moment,mass,monomial] using h ∅ (by simp)
  unfold IsRelation
  funext i
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply]
  cases i with
  | none => simpa [point,terms,Finset.sum_apply,Pi.single_apply] using ht
  | some i =>
    have hh (s : Bits n) : point (terms s) (some i) = GridMoments.bit (s i) := by
      simp [point,terms,GridMoments.bit,Finset.sum_apply,Pi.single_apply]
    simp_rw [hh]
    have hz := on_bit ι l h i
    simp only [mass,sign,mul_sub,mul_one,Finset.sum_sub_distrib,ht,mul_left_comm _ (2:ℤ),
      ← Finset.mul_sum] at hz
    omega

theorem realized (M : Cell → ℤ) :
    ∃ z : C →₀ ℤ, IsRelation features z ∧
      ∀ U : Cell, a+2 < U.card → moment z source U = M U := by
  obtain ⟨z,hz⟩ := prescribe source (onto ι l) (fun U ↦ if a+2 < U.card then M U else 0)
  refine ⟨z,(criterion ι l z).mpr (fun U h ↦ ?_),fun U h ↦ ?_⟩
  · rw [hz,ite_eq_right (not_lt.mpr h)]
  rw [hz,ite_eq_left h]

end

end FormalProof4FHE.LWE.GSWOneCircular.GridLift
