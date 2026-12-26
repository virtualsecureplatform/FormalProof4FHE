import FormalProof4FHE.LWE.GSWOneCircularNativeColumnFamily

/-! # Moving a response comparison by guessing one bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePublic
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)

/-! ## Column permutations at a fixed binary secret -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Ord" => Tangent.Twin.fixed
local notation "IID" => ProbComp.sampleIID m
local notation "Ix" => Equiv.Perm (Fin m)

def cols (π : Ix) (A : Mask) : Mask := fun i j ↦ A i (π j)

def permute (π : Ix) (X : Raw) : Raw := (cols π X.1,X.2 ∘ π)

omit [NeZero q] in
theorem permute_add (π : Ix) (X Y : Raw) :
    permute π (X + Y) = permute π X + permute π Y := rfl

omit [NeZero q] in
def colsEquiv (π : Ix) : Mask ≃ Mask where
  toFun := cols π
  invFun := cols π.symm
  left_inv A := by ext i j; simp [cols]
  right_inv A := by ext i j; simp [cols]

def reorder {X : Type} (π : Ix) : (Fin m → X) ≃ (Fin m → X) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

theorem iid_permute {X : Type} [Fintype X] (χ : ProbComp X) (π : Ix) (F : (Fin m → X) → ℝ) :
    expectation (IID χ) (fun e ↦ F (e ∘ π)) = expectation (IID χ) F := by
  unfold expectation
  refine Fintype.sum_equiv (reorder π) _ _ fun e ↦ ?_
  have h : Pr[= e ∘ π | IID χ] = Pr[= e | IID χ] := by
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,Function.comp_apply]
    exact Fintype.prod_equiv π _ _ fun _ ↦ rfl
  change _ = Pr[= e ∘ π | IID χ].toReal * F (e ∘ π)
  rw [h]

noncomputable def run (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) :=
  score (Ord χ m s) (fun X ↦ F (X + R))

theorem permute_fixed (χ : ProbComp Q) (s : K) (π : Ix) (F : Test) :
    score (Ord χ m s) (fun X ↦ F (permute π X)) = score (Ord χ m s) F := by
  simp only [score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (colsEquiv π) _ _ fun A ↦ ?_
  exact iid_permute χ π (fun e ↦ Pr[= true | F (cols π A,binaryEmbed s ᵥ* cols π A + e)].toReal)

end

/-! ## A random mask row controlled by one guessed secret bit -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "IID" => ProbComp.sampleIID m
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))

def rowMask (i : Fin n) (v : Body) : Mask := fun j t ↦ (Pi.single i (v t) : Fin n → Q) j

def offset (i : Fin n) (b : Bool) (v : Body) : Raw :=
  (rowMask i v,if b then v else 0)

def effect (s : K) (i : Fin n) (b : Bool) (v : Body) : Body :=
  (if b then v else 0) - (if s i then v else 0)

omit [NeZero q] in
theorem row_phase (s : K) (i : Fin n) (v : Body) :
    binaryEmbed s ᵥ* rowMask i v = if s i then v else 0 := by
  funext j
  change binaryEmbed s ⬝ᵥ Pi.single i (v j) = _
  cases hs : s i <;> simp [binaryEmbed,hs,dotProduct_single]

omit [NeZero q] in
theorem absorb (s : K) (i : Fin n) (b : Bool) (v : Body) (A : Mask) (e : Body) :
    (A,binaryEmbed s ᵥ* A + e) + offset i b v =
      (A + rowMask i v,binaryEmbed s ᵥ* (A + rowMask i v) + e) +
        ((0,effect s i b v) : Raw) := by
  simp only [offset,Prod.mk_add_mk,add_zero,vecMul_add,row_phase,effect]
  congr 1
  abel

theorem row_shift (χ : ProbComp Q) (s : K) (i : Fin n) (b : Bool) (v : Body)
    (R : Raw) (F : Test) :
    run χ s (offset i b v + R) F = run χ s ((0,effect s i b v) + R) F := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,← add_assoc,absorb]
  exact Fintype.expect_equiv (Equiv.addRight (rowMask i v)) _ _ fun _ ↦ rfl

theorem all_random (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) :
    (𝔼 v : Body, run χ s ((0,v) + R) F) = idealScore F := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← add_assoc,Prod.mk_add_mk,add_zero]
  rw [Finset.expect_comm,NativePad.avg_prod (X := Mask)]
  refine Fintype.expect_equiv (Equiv.addRight R.1) _ _ fun A ↦ ?_
  rw [← HelperEntropy.exchange]
  refine Eq.trans ?_ (expectation_const (IID χ) _)
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + e + R.2)) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addLeft,Equiv.coe_addRight]
  rw [add_right_comm _ R.2 v]
  rfl

theorem pass (χ : ProbComp Q) (s : K) (i : Fin n) (R : Raw) (F : Test) :
    (𝔼 v : Body, run χ s (offset i (s i) v + R) F) = run χ s R F := by
  simp only [row_shift,effect,sub_self,show ((0,0) : Raw) = 0 from rfl,zero_add,
    Finset.expect_const Finset.univ_nonempty]

theorem miss (χ : ProbComp Q) (s : K) (i : Fin n) (R : Raw) (F : Test) :
    (𝔼 v : Body, run χ s (offset i (!(s i)) v + R) F) = idealScore F := by
  rw [← all_random χ s R F]
  simp only [row_shift]
  cases hs : s i
  · simp [effect,hs]
  refine Fintype.expect_equiv (Equiv.neg (Body)) _ _ fun v ↦ ?_
  simp [effect,hs]

end

/-! ## A fixed permutation and a one-bit choice of translation -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Ix" => Equiv.Perm (Fin m)
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))

def move (π : Ix) (Z : Raw) (F : Test) : Test := fun X ↦ F (permute π X + Z)

theorem move_run (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) (π : Ix) (Z : Raw) :
    run χ s R (move π Z F) = run χ s (permute π R + Z) F := by
  simp only [run,move,permute_add,add_assoc]
  exact permute_fixed χ s π (fun X ↦ F (X + (permute π R + Z)))

theorem switch (χ : ProbComp Q) (s : K) (R : Raw) (F : Test)
    (π : Ix) (i : Fin n) (Z : Bool → Raw) :
    2 * (𝔼 b, 𝔼 v : Body, run χ s R (move π (offset i b v + Z b) F)) =
      run χ s (permute π R + Z (s i)) F + idealScore F := by
  simp only [move_run,add_left_comm (permute π R)]
  rw [NativeColumn.fair_coin (s i),pass,miss]
  ring

def bump (j : Pos) (u : Q) : Raw := (0,Pi.single j u)

omit [NeZero q] in
theorem permute_bump (a j : Pos) (u : Q) :
    permute (Equiv.swap a j) (bump a u : Raw) = bump j u := by
  refine Prod.ext rfl (funext fun x ↦ ?_)
  have he : (Equiv.swap a j) x = a ↔ x = j := by
    rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]
  by_cases hx : x = j
  · subst x
    simp [permute,bump]
  simp [permute,bump,hx,mt he.mp hx]

noncomputable def gap (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) (j : Pos) (u : Q) :=
  run χ s R F - run χ s (R + bump j u) F

theorem switch_gap (χ : ProbComp Q) (s : K) (R : Raw) (F : Test)
    (a j : Pos) (u : Q) (i : Fin n) (Z : Bool → Raw)
    (hz : permute (Equiv.swap a j) R + Z (s i) = R) :
    2 * (𝔼 b, 𝔼 v : Body, gap χ s R (move (Equiv.swap a j) (offset i b v + Z b) F) a u) =
      gap χ s R F j u := by
  simp only [gap,Finset.expect_sub_distrib,mul_sub,switch,permute_add,permute_bump]
  rw [add_right_comm (permute (Equiv.swap a j) R) (bump j u),hz,add_sub_add_right_eq_sub]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePublic
