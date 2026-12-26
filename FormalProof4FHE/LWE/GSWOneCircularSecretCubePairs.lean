import FormalProof4FHE.LWE.GSWOneCircularSecretCubeLift

/-! # Synchronized row exchanges and their exceptional keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretCube
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## One independent switch per group of row pairs -/

section

variable {n m u q w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u
variable {l : ℕ}
variable (P : Fin u × Fin l × Bool ↪ Fin n)

def switch (x : Tickets) (a : Fin u × Fin l × Bool) : Fin u × Fin l × Bool :=
  (a.1,a.2.1,a.2.2 ^^ x a.1)

theorem twice (x : Tickets) : Function.Involutive (switch (l := l) x) := by
  rintro ⟨i,j,b⟩
  simp [switch]

noncomputable def move (x : Tickets) : Equiv.Perm (Fin n) :=
  ((twice (l := l) x).toPerm _).extendDomain (p := (· ∈ Set.range P)) (Equiv.ofInjective P P.injective)

theorem move_at (x : Tickets) (i : Fin u) (j : Fin l) (b : Bool) :
    move P x (P (i,j,b)) = P (i,j,b ^^ x i) :=
  Equiv.Perm.extendDomain_apply_image (p := (· ∈ Set.range P)) ((twice (l := l) x).toPerm _)
    (Equiv.ofInjective P P.injective) (i,j,b)

theorem move_out (x : Tickets) (a : Fin n) (ha : a ∉ Set.range P) :
    move P x a = a :=
  Equiv.Perm.extendDomain_apply_not_subtype (p := (· ∈ Set.range P)) ((twice (l := l) x).toPerm _)
    (Equiv.ofInjective P P.injective) ha

theorem move_mul (x y : Tickets) (a : Fin n) :
    move P x (move P y a) = move P (Parity.combine x y) a := by
  by_cases hh : a ∈ Set.range P
  · obtain ⟨⟨i,j,b⟩,rfl⟩ := hh
    simp only [move_at,Parity.combine,Bool.xor_assoc,Bool.xor_comm (x i)]
  simp only [move_out P _ _ hh]

theorem move_zero (a : Fin n) : move P (fun _ ↦ false) a = a := by
  by_cases hh : a ∈ Set.range P
  · obtain ⟨⟨i,j,b⟩,rfl⟩ := hh
    simp [move_at]
  exact move_out P _ _ hh

theorem involutive (x : Tickets) : Function.Involutive (move P x) := by
  intro a
  rw [move_mul,show Parity.combine x x = (fun _ ↦ false) by funext i; simp [Parity.combine],
    move_zero]

noncomputable def rotated (s : K) (x : Tickets) : K := s ∘ move P x

noncomputable def slope (s : K) : Matrix (Fin u) (Fin n) Q :=
  fun i a ↦ binaryEmbed (rotated P s (fun b ↦ decide (b = i))) a - binaryEmbed s a

theorem linear (s : K) (x : Tickets) :
    (binaryEmbed (rotated P s x) : Fin n → Q) = binaryEmbed s + binaryEmbed x ᵥ* slope P s := by
  funext a
  rw [Pi.add_apply,vecMul,dotProduct]
  by_cases hh : a ∈ Set.range P
  · obtain ⟨⟨i,j,b⟩,rfl⟩ := hh
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [slope,binaryEmbed,rotated,Function.comp_apply,move_at,decide_true]
      cases x i <;> simp
    intro a _ ha
    simp [slope,binaryEmbed,rotated,move_at,Ne.symm ha]
  simp [slope,binaryEmbed,rotated,move_out P _ _ hh]

def family (i : Fin u) : Fin l × Bool ↪ Fin n where
  toFun a := P (i,a)
  inj' := fun _ _ he ↦ (Prod.mk.inj (P.injective he)).2

def Ready (s : K) := ∀ i, WordSwap.unequal (family P i) s ≠ (fun _ ↦ false)

theorem witness (s : K) (hs : Ready P s) :
    ∃ e : Sel, ∀ x i, rotated P s x (e i) = x i := by
  have he (i : Fin u) : ∃ (j : Fin l) (b : Bool),
      s (P (i,j,b)) = false ∧ s (P (i,j,!b)) = true := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs i)
    change (s (P (i,j,false)) ^^ s (P (i,j,true))) ≠ false at hj
    refine ⟨j,?_⟩
    cases ha : s (P (i,j,false))
    · exact ⟨false,ha,by simpa [ha] using hj⟩
    exact ⟨true,by simpa [ha] using hj,ha⟩
  choose a b hb using he
  let e : Sel := ⟨fun i ↦ P (i,a i,b i),fun _ _ hh ↦ (Prod.mk.inj (P.injective hh)).1⟩
  refine ⟨e,fun x i ↦ ?_⟩
  change s (move P x (P (i,a i,b i))) = x i
  rw [move_at]
  cases x i
  · simpa using (hb i).1
  simpa using (hb i).2

theorem chart (s : K) (hs : Ready P s) (v : Body) :
    ∃ C : Chart n m u q, C.key = rotated P s ∧ C.shift = fun _ ↦ v := by
  obtain ⟨e,he⟩ := witness P s hs
  refine ⟨⟨rotated P s,fun _ ↦ v,e,he,fun A ↦ slope P s * A,
    fun A ↦ binaryEmbed s ᵥ* A + v,?_⟩,rfl,rfl⟩
  intro A x
  rw [linear P s x,add_vecMul,vecMul_vecMul,add_right_comm]

end

/-! ## Conditional scores along the row permutations and the exceptional keys -/

section

variable {n m u q w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Tickets" => Bits u
variable {l : ℕ}
variable (P : Fin u × Fin l × Bool ↪ Fin n)

noncomputable def rows (x : Tickets) : (Mask) ≃ (Mask) where
  toFun A := fun i j ↦ A (move P x i) j
  invFun A := fun i j ↦ A (move P x i) j
  left_inv A := Matrix.ext fun i j ↦ congrArg (fun t ↦ A t j) (involutive P x i)
  right_inv A := Matrix.ext fun i j ↦ congrArg (fun t ↦ A t j) (involutive P x i)

noncomputable def reorder (x : Tickets) : Raw ≃ Raw :=
  Equiv.prodCongr (rows P x) (Equiv.refl _)

theorem phase (s : K) (x : Tickets) (A : Mask) :
    binaryEmbed (rotated P s x) ᵥ* rows P x A = binaryEmbed s ᵥ* A := by
  funext j
  exact Fintype.sum_equiv (move P x) _ _ fun _ ↦ rfl

theorem fixed [NeZero q] (χ : ProbComp Q) (s : K) (x : Tickets) (v : Body) (F G : Test)
    (h : ∀ X, accept G (reorder P x X) = accept F X) :
    run χ (rotated P s x) (0,v) G = run χ s (0,v) F := by
  simp only [score,run,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv (rows P x) _ _ fun A ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  simp only [phase,Prod.mk_add_mk,add_zero]
  exact (h (A,binaryEmbed s ᵥ* A + e + v)).symm

theorem ideal [NeZero q] (x : Tickets) (F G : Test)
    (h : ∀ X, accept G (reorder P x X) = accept F X) :
    score ($ᵗ Raw) G = score ($ᵗ Raw) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact (Fintype.expect_equiv (reorder P x) _ _ fun X ↦ (h X).symm).symm

noncomputable def penalty (s : K) : ℝ :=
  ∑ i : Fin u, if WordSwap.unequal (family P i) s = (fun _ ↦ false) then 1 else 0

theorem penalty_nonneg (s : K) : 0 ≤ penalty P s := by
  unfold penalty
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem penalty_one (s : K) (hs : ¬Ready P s) : 1 ≤ penalty P s := by
  unfold Ready at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  unfold penalty
  exact le_trans (by simp [hi] : (1:ℝ) ≤
      if WordSwap.unequal (family P i) s = (fun _ ↦ false) then 1 else 0)
    (Finset.single_le_sum (f := fun a ↦
      if WordSwap.unequal (family P a) s = (fun _ ↦ false) then (1:ℝ) else 0)
      (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ i))

theorem mean_penalty : (𝔼 s, penalty P s) = u * (1/2:ℝ)^l := by
  have he (i : Fin u) :
      (𝔼 s, if WordSwap.unequal (family P i) s = (fun _ ↦ false) then (1:ℝ) else 0) =
        (1/2:ℝ)^l := by
    rw [WordSwap.fair (family P i) (fun x ↦ if x = (fun _ ↦ false) then (1:ℝ) else 0)]
    simp [Bits]
  simp only [penalty,Finset.expect_sum_comm,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretCube
