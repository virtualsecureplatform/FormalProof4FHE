import FormalProof4FHE.LWE.GSWOneCircularHintPrefixProduct

/-! # A product with a known first endpoint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrefixPrivacy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open NativeBias (uniform_average)

open OuterPacking (values)

open NativeSpread (SmallCost)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)
open OneProduct (product)

open HintPrefix (keep)
open Restriction (join Masks)

/-! ## Removing a product row with a public mask translation -/

section
variable {q n m w u r T : ℕ} [NeZero q]
local notation "A₀" => Restriction.Masks q n m
local notation "Obs" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "S" => batch q n m w

variable (η : ProbComp (ZMod q))

def translate (U : A₀) (F : Test) (X : Obs) := F (X.1-U,X.2)

theorem real (U : A₀) (s : Bits n) (F : Test) :
    (expectation (ProbComp.sampleIID m η) fun e ↦ 𝔼 A : A₀,
      yes (F (A,binaryEmbed s ᵥ* A + (e + binaryEmbed s ᵥ* U)))) =
      score (Tangent.Twin.fixed η m s) (translate U F) := by
  simp only [score,Tangent.Twin.fixed,translate,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,HintExtract.commute]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
  change yes (F _) = yes (F (A+U-U,binaryEmbed s ᵥ* (A+U)+e))
  rw [add_sub_cancel_right,vecMul_add,add_right_comm,add_assoc]

theorem uniform (U : A₀) (F : Test) :
    score ($ᵗ Obs) (translate U F) = score ($ᵗ Obs) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod]
  exact Fintype.expect_equiv (Equiv.subRight U) _ _ fun _ ↦ rfl

omit [NeZero q] in
theorem builds (hq : q = 2^w) (U : A₀) :
    Builds S (pull (fun X : Obs ↦ (X.1-U,X.2)) S) ((n+1)*m*w*adder w) := by
  apply bundle
  constructor
  · intro i j
    have he (X : Obs) : (X.1-U) i j = X.1 i j + (-U i j) := by simp [sub_eq_add_neg]
    simp only [he]
    simpa only [zero_add] using plus hq (input.mask i j) (constant (-U i j))
  · exact fun j ↦ (input.body j).budget (Nat.zero_le _)

end

/-! ## The conditional score after fixing the prefix -/

section
variable {q n m w u r T : ℕ} [NeZero q]
local notation "A₀" => Restriction.Masks q n m
local notation "Obs" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "S" => batch q n m w

variable (η : ProbComp (ZMod q))

variable (e : Fin u ⊕ Fin r ≃ Fin n)

theorem stage (hq : q = 2^w) (hm : m ≤ T) (U : A₀) (b : Bits r) {F : Test} {a : ℕ}
    (hf : Mixture S F a) {δ : ℝ}
    (hc : SmallCost q u T w ((n+1)*T*w*adder w+((n+1)*m*w*adder w+a)) η δ) :
    (𝔼 x, |score (Tangent.Twin.fixed η m (join e Bool (x,b))) (translate U F) -
      score ($ᵗ Obs) F|) ≤ δ := by
  have hs : Mixture S (translate U F) ((n+1)*m*w*adder w+a) :=
    NativeCoupled.compose _ (builds hq U) hf
  have ht : Mixture (batch q n T w) (translate U F ∘ firstCols hm)
      ((n+1)*m*w*adder w+a) := by
    rw [← zero_add ((n+1)*m*w*adder w+a)]
    exact NativeCoupled.compose _ (PackedOrdinary.wires hm) hs
  simpa only [PackedOrdinary.ordinary,PackedOrdinary.fair,uniform] using
    BlockLWE.block η e hq b ht hc

end

/-! ## Separating the fixed and random vertices -/

section
variable {n r u : ℕ}

def split (hr : r+u=n) : Fin u ⊕ Fin r ≃ Fin n :=
  ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr hr)

theorem constant (hr : r+u=n) (b : Bits r) (x y : Bits u) :
    keep r (join (split hr) Bool (x,b)) = keep r (join (split hr) Bool (y,b)) := by
  funext i
  obtain ⟨i,rfl⟩ := (split hr).surjective i
  cases i with
  | inl j =>
    have h : ¬ ((split hr) (.inl j)).val < r := by
      simp [split]
    simp [HintPrefix.keep,h]
  | inr j =>
    simp [HintPrefix.keep,Restriction.join]

variable {q : ℕ}

def patch (z : ZMod q) (a : Bits n) : Masks q n (n*n) :=
  Matrix.of fun i j ↦ if i = (finProdFinEquiv.symm j).2 then
    if a (finProdFinEquiv.symm j).1 then z else 0 else 0

theorem dot (z : ZMod q) (a s : Bits n) :
    binaryEmbed s ᵥ* patch z a = values z a s := by
  funext j
  rw [vecMul_apply,dotProduct,Finset.sum_eq_single (finProdFinEquiv.symm j).2]
  · simp [patch,values,binaryEmbed]
    split_ifs <;> simp_all
  · intro i _ hi
    simp at hi
    simp [patch,hi]
  · simp

def signal (z : ZMod q) (r : ℕ) (s : Bits n) := values z (keep r s) s

theorem rows_eq (hr : r+u=n) (z : ZMod q) (b : Bits r) (x : Bits u) :
    signal z r (join (split hr) Bool (x,b)) =
      binaryEmbed (join (split hr) Bool (x,b)) ᵥ*
        patch z (keep r (join (split hr) Bool (fun _ ↦ false,b))) := by
  rw [dot,signal,constant hr b x (fun _ ↦ false)]

end

/-! ## Ordinary LWE on the remaining binary vertices -/

section
variable {q n m w u r T : ℕ} [NeZero q]
local notation "Obs" => BatchTranscript (ZMod q) n (n*n)
local notation "Test" => BatchTranscript (ZMod q) n (n*n) → ProbComp Bool
local notation "S" => batch q n (n*n) w

variable (η : ProbComp (ZMod q))

theorem block (hq : q = 2^w) (hm : n*n ≤ T) (hr : r+u=n) (z : ZMod q)
    {F : Test} {a : ℕ} (hf : Mixture S F a) {δ : ℝ}
    (hc : SmallCost q u T w ((n+1)*T*w*adder w+((n+1)*(n*n)*w*adder w+a)) η δ) :
    |score (PackedTriangle.source η (signal (n := n) z r)) F - score ($ᵗ Obs) F| ≤ δ := by
  rw [RadixDrift.many,BlockLWE.split (split hr)]
  rw [← Finset.expect_const (ι := Bits r) Finset.univ_nonempty (score ($ᵗ Obs) F)]
  refine uniform_average _ _ ?_
  intro b
  rw [← Finset.expect_const (ι := Bits u) Finset.univ_nonempty (score ($ᵗ Obs) F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp only [rows_eq,real]
  exact stage η (split hr) hq hm _ b hf hc

end

end FormalProof4FHE.LWE.GSWOneCircular.PrefixPrivacy
