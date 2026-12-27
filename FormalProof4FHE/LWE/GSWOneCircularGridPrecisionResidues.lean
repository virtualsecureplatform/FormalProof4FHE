import FormalProof4FHE.LWE.GSWOneCircularGridLiftChanges

/-! # Precision and triangular inversion for grid shifts -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridPrecision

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
open GridLift (offset high)
open GridMoments (residual)
open NativeHints (baseLevel)

/-! ## Precision of a signed power of two -/

section

theorem dyadic (W b : ℕ) (x y : ℤ) :
    (2:ZMod (2^W))^b * (x:ZMod (2^W)) = 2^b * (y:ZMod (2^W)) ↔
      (x:ZMod (2^(W-b))) = (y:ZMod (2^(W-b))) := by
  have h (x : ℤ) : ((2^b*x : ℤ) : ZMod (2^W)) = 2^b * (x:ZMod (2^W)) := by push_cast; rfl
  rw [← h,← h,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub,← mul_sub]
  push_cast
  rcases le_total b W with hb|hb
  · have he : (2:ℤ)^W = 2^b*2^(W-b) := by rw [← pow_add,Nat.add_sub_of_le hb]
    rw [he,mul_dvd_mul_iff_left (by positivity)]
  rw [Nat.sub_eq_zero_of_le hb,pow_zero]
  exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _) (one_dvd _)

theorem square_sign {R : Type} [CommRing R] (b : ℕ) :
    (-1:R)^b * (-1)^b = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem remove_sign {R : Type} [CommRing R] {u x y : R} (hu : u*u = 1) :
    u*x = u*y ↔ x = y := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  simpa only [← mul_assoc,hu,one_mul] using congrArg (u * ·) h

theorem signed (k b : ℕ) (x y : ℤ) :
    let R := modulus k
    (2:ZMod R)^cutoff k * (((-2:ℤ)^b * x : ℤ):ZMod R) =
      2^cutoff k * (((-2:ℤ)^b * y : ℤ):ZMod R) ↔
        (x:ZMod (2^(width k-(cutoff k+b)))) = (y:ZMod (2^(width k-(cutoff k+b)))) := by
  dsimp
  push_cast
  have h (z : ZMod (modulus k)) : (2:ZMod (modulus k))^cutoff k * ((-2)^b * z) =
      (-1)^b * (2^(cutoff k+b) * z) := by rw [neg_pow,pow_add]; ring
  rw [h,h,remove_sign (square_sign b)]
  rw [show modulus k = 2^width k by unfold modulus; rfl]
  exact dyadic (width k) (cutoff k+b) x y

end

/-! ## Recovering each residue from support sums -/

section

variable {G : Type} [AddCommGroup G] {t : ℕ}
local notation "Cell" => Finset (Fin t)

theorem subsets (f g : Cell → G) (m : ℕ) :
    (∀ U : Cell, U.card ≤ m → ∑ T ∈ U.powerset, f T = ∑ T ∈ U.powerset, g T) ↔
      ∀ T : Cell, T.card ≤ m → f T = g T := by
  constructor
  · intro h U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro hu
      have hm : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl U)
      have hs : ∑ T ∈ U.powerset.erase U, f T = ∑ T ∈ U.powerset.erase U, g T := by
        apply Finset.sum_congr rfl
        intro T ht
        obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp ht
        have hl := Finset.mem_powerset.mp hsub
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hl,hne⟩) ((Finset.card_le_card hl).trans hu)
      have he := h U hu
      rw [← Finset.add_sum_erase _ f hm,← Finset.add_sum_erase _ g hm,hs] at he
      exact add_right_cancel he
  exact fun h _ hu ↦ Finset.sum_congr rfl fun T ht ↦
    h T ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hu)

end

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)

def precision (r j : ℕ) : ℕ :=
  if r < j ∧ j ≤ 2*r then width k - (cutoff k + (j-2)) else 0

def term (r : ℕ) (M : Word → ℤ) (T : Word) : Q :=
  if r < T.card then (2:Q)^cutoff k * (((-2:ℤ)^(T.card-2) * M T : ℤ):Q) else 0

def residues (r : ℕ) (M : Word → ℤ) (T : Word) :=
  (M T : ZMod (2^precision k r T.card))

def row (r : ℕ) (M : Word → ℤ) (U : Word) :=
  (2:Q)^cutoff k * (residual r M U : Q)

theorem row_sum (r : ℕ) (M : Word → ℤ) (U : Word) :
    row k r M U = ∑ T ∈ U.powerset, term k r M T := by
  rw [row,GridMoments.residual,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  unfold term
  split <;> simp

theorem entry_iff (r : ℕ) (M P : Word → ℤ) (T : Word) (ht : T.card ≤ 2*r) :
    term k r M T = term k r P T ↔ residues k r M T = residues k r P T := by
  unfold term
  by_cases h : r < T.card
  · simp only [h,ite_true]
    unfold residues
    rw [show precision k r T.card = width k - (cutoff k + (T.card-2)) from
      ite_eq_left (And.intro h ht)]
    exact signed k (T.card-2) (M T) (P T)
  rw [ite_eq_right h,ite_eq_right h]
  refine iff_of_true rfl ?_
  unfold residues
  rw [show precision k r T.card = 0 from ite_eq_right (fun ha ↦ h ha.1),pow_zero]
  exact Subsingleton.elim _ _

theorem sums_iff (r : ℕ) (M P : Word → ℤ) :
    (∀ U : Word, U.card ≤ 2*r → row k r M U = row k r P U) ↔
      residues k r M = residues k r P := by
  simp_rw [row_sum]
  rw [subsets]
  constructor
  · intro h
    funext T
    by_cases ht : T.card ≤ 2*r
    · exact (entry_iff k r M P T ht).mp (h T ht)
    unfold residues
    rw [show precision k r T.card = 0 from ite_eq_right (fun ha ↦ ht ha.2),pow_zero]
    exact Subsingleton.elim _ _
  exact fun h T ht ↦ (entry_iff k r M P T ht).mpr (congrFun h T)

end

end FormalProof4FHE.LWE.GSWOneCircular.GridPrecision
