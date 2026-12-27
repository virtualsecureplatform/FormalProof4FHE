import FormalProof4FHE.LWE.GSWOneCircularGridLiftInterpolation

/-! # All and only the shifts from higher seed moments -/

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

/-! ## Exact image of the fresh response changes -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)

local notation "Cls" => fiber k ι l

theorem obtain_table (M : Word → ℤ) :
    ∃ z : Cls →₀ ℤ, IsRelation (fun s : Cls ↦ terms s.val) z ∧
      ∀ i j, coefficient k z i j = (table ι l M i j : Q) := by
  obtain ⟨z,hz,he⟩ := realized ι l M
  refine ⟨z,hz,fun i j ↦ ?_⟩
  refine (GridMoments.cast k (C := Cls) z i j).trans ?_
  erw [GridMoments.expansion ι l (by omega) (fun y : Cls ↦ y.property) hz]
  apply congrArg (Int.cast (R := Q))
  rw [GridMoments.table,GridMoments.table]
  apply congrArg (sign (l i ^^ l j) * ·)
  unfold GridMoments.residual
  apply Finset.sum_congr rfl
  intro U _
  split
  · rename_i hu
    erw [he U hu]
  rfl

noncomputable def offset (M : Word → ℤ) : Y := fun c ↦
  match address k c with
  | none => 0
  | some (i,j,b) => -((2:Q)^b.val) * (table ι l M i j : Q)

theorem at_public (M : Word → ℤ) (j : Fin Pub) :
    offset k ι l M (publicColumn (native k) (n := N) (p := Pub) j) = 0 := by
  simp only [offset,NativeHints.address_public]

theorem at_linear (M : Word → ℤ) (i : Pos) (b : Dig) :
    offset k ι l M (levelRow k (i,0) b) = 0 := by
  simp only [offset,NativeHints.address_body]

theorem at_pair (M : Word → ℤ) (i j : Pos) (b : Dig) :
    offset k ι l M (levelRow k (i,j.succ) b) = -((2:Q)^b.val) * (table ι l M i j : Q) := by
  simp only [offset,NativeHints.address_pair]

theorem applies (M : Word → ℤ) : offset k ι l M ∈ group k Cls sig := by
  obtain ⟨z,hz,he⟩ := obtain_table k ι l M
  refine AffineRelations.mem_shifts.mpr ⟨z,hz,?_⟩
  funext c
  refine NativeCarry.each k (P := fun t ↦
    (linearCombination ℤ (fun y : Cls ↦ sig y.val) z : Y) t = offset k ι l M t) ?_ ?_ c
  · intro j
    rw [at_public]
    refine (RelationNoise.value k z _).trans ?_
    simp only [RelationNoise.public_value,mul_zero,Finset.sum_const_zero]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero =>
    rw [at_linear]
    refine (RelationNoise.value k z _).trans ?_
    rw [← mul_zero ((2:Q)^b.val),← RelationNoise.first k hz i,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [RelationNoise.direct,mul_left_comm]
  | succ j =>
    rw [at_pair]
    refine (RelationNoise.value k z _).trans ?_
    rw [← he,coefficient,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [RelationNoise.pair,mul_left_comm,mul_assoc (z y : Q)]

theorem full {v : Y} : v ∈ group k Cls sig ↔ ∃ M, v = offset k ι l M := by
  refine ⟨fun hv ↦ ?_,by rintro ⟨M,rfl⟩; exact applies k ι l M⟩
  obtain ⟨z,hz,hp,hd,h⟩ := RelationNoise.shape k hv
  obtain ⟨M,he⟩ := GridMoments.all_pairs k ι l (by omega) (fun _ hx ↦ hx) z hz
  refine ⟨M,?_⟩
  funext c
  refine NativeCarry.each k (P := fun t ↦ v t = offset k ι l M t) ?_ ?_ c
  · intro j
    rw [hp,at_public]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero => rw [hd,at_linear]
  | succ j => rw [h,at_pair,he]

end

/-! ## All and only the upper changes from grid moments -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)
local notation "hClass" => group k (fiber k ι l) (phase k)

noncomputable def trim (v : Y) : Y := fun c ↦ if UpperClass.keep k c then v c else 0

theorem trim_add (u v : Y) : trim k (u+v) = trim k u + trim k v := by
  funext c
  by_cases h : UpperClass.keep k c <;> simp [trim,h]

theorem trim_group (C : Set Ks) {v : Y} :
    v ∈ group k C (phase k) ↔ ∃ u ∈ group k C sig, v = trim k u := by
  constructor
  · intro hv
    obtain ⟨u,hu,he⟩ := UpperClass.group_map k C hv
    exact ⟨u,hu,funext he⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨z,hz,rfl⟩ := AffineRelations.mem_shifts.mp hu
  refine AffineRelations.mem_shifts.mpr ⟨z,hz,?_⟩
  funext c
  simp only [trim,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    UpperClass.phase_at]
  by_cases h : UpperClass.keep k c <;> simp [h]

noncomputable def high (M : Word → ℤ) := trim k (offset k ι l M)

theorem restricted {v : Y} : v ∈ hClass ↔ ∃ M, v = high k ι l M := by
  rw [trim_group]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨M,rfl⟩ := (full k ι l).mp hu
    exact ⟨M,rfl⟩
  rintro ⟨M,rfl⟩
  exact ⟨_,applies k ι l M,rfl⟩

theorem offset_sum (M P : Word → ℤ) (i j : Pos) :
    table ι l (M+P) i j = table ι l M i j + table ι l P i j := by
  simp only [GridMoments.table,GridMoments.residual,Pi.add_apply,
    ← Finset.sum_add_distrib,← mul_add]
  apply congrArg (sign (l i ^^ l j) * ·)
  apply Finset.sum_congr rfl
  intro T _
  split <;> simp [mul_add]

theorem high_add (M P : Word → ℤ) :
    high k ι l (M+P) = high k ι l M + high k ι l P := by
  rw [high,high,high,← trim_add]
  apply congrArg (trim k)
  funext c
  simp only [offset,Pi.add_apply]
  cases address k c with
  | none => simp
  | some x =>
    obtain ⟨i,j,b⟩ := x
    simp [offset_sum,mul_add]

theorem high_pair (M : Word → ℤ) (i j : Pos) (b : Dig) :
    high k ι l M (levelRow k (i,j.succ) b) =
      if cutoff k ≤ b.val then -((2:Q)^b.val) * (table ι l M i j : Q) else 0 := by
  simp only [high,trim,UpperClass.keep,NativeHints.address_pair,at_pair]
  by_cases hij : i = j
  · subst j
    have he : (supportAt ι i i).card ≤ a+2 := by simp [GridExposure.self]
    simp [GridMoments.affine_pair ι l M he]
  simp [hij]

end

end FormalProof4FHE.LWE.GSWOneCircular.GridLift
