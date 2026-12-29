import FormalProof4FHE.LWE.GSWOneCircularFirstMaskSecurity

/-! # The sign of one binary direction in a fresh table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Twin (fixed)
open PackedOrdinary (shift)
open Sketch (accept)

open NativeMeasure (countAt)
open DigitSlice (avg layer)
open NativeColumn (fair_coin)

/-! ## An arbitrary visible binary direction in one column -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (c : Fin n)

def given (χ : ProbComp R) (Z : Tag) (s : Ks) : ProbComp Tr :=
  shift (Z s) <$> fixed χ n s

theorem marginal (χ : ProbComp R) (Z : Tag) (F : Test) :
    score (PackedTriangle.source χ Z) F = 𝔼 s, score (given χ Z s) F := by
  rw [PackedOrdinary.tagged]
  simp only [given,score,map_eq_bind_pure_comp,bind_assoc,LawfulMonad.pure_bind,Function.comp_def]

def bump (x : Ks) (j : ℕ) (z : R) : Tr :=
  ((fun i ↦ Pi.single c ((2:R)^j * binaryEmbed x i)),Pi.single c z)

def offset (z : R) : Tr := (0,Pi.single c z)

theorem dot (s x : Ks) :
    (binaryEmbed s ⬝ᵥ binaryEmbed x : R) = (countAt x s : R) := by
  rw [countAt,Nat.cast_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hs : s i <;> simp [binaryEmbed,hx,hs]

theorem phase (s x : Ks) (j : ℕ) (z : R) :
    (bump c x j z).2 - binaryEmbed s ᵥ* (bump c x j z).1 =
      Pi.single c (z - 2^j*(countAt x s:R)) := by
  funext i
  by_cases hi : i = c
  · subst i
    simp only [bump,Pi.sub_apply,vecMul,Pi.single_eq_same]
    change z - binaryEmbed s ⬝ᵥ ((2:R)^j • (binaryEmbed x : V)) = _
    rw [dotProduct_smul,dot,smul_eq_mul]
  simp [bump,Pi.sub_apply,vecMul,Pi.single_eq_of_ne hi,dotProduct]

noncomputable def profile (χ : ProbComp R) (Z : Tag) (s : Ks) (F : Test) (z : R) :=
  score (given χ Z s) (fun X ↦ F (X + offset c z))

theorem move (χ : ProbComp R) (Z : Tag) (s x : Ks) (j : ℕ) (F : Test) (z : R) :
    score (given χ Z s) (fun X ↦ F (X + bump c x j z)) =
      profile c χ Z s F (z - 2^j*(countAt x s:R)) := by
  let B := bump c x j z
  simp only [profile,score,given,Tangent.Twin.fixed,map_eq_bind_pure_comp,bind_assoc,
    LawfulMonad.pure_bind,Function.comp_apply]
  rw [PartialSearch.event,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight B.1) _ _ fun A ↦ ?_
  apply congrArg ENNReal.toReal
  apply congrArg (fun P : ProbComp Bool ↦ Pr[= true | P])
  apply congrArg (Bind.bind (ProbComp.sampleIID n χ))
  funext f
  apply congrArg F
  change (A,binaryEmbed s ᵥ* A + f + Z s) + B =
    (A+B.1,binaryEmbed s ᵥ* (A+B.1) + f + Z s) + offset c _
  refine Prod.ext (by simp [offset]) ?_
  simp only [offset,Prod.snd_add,← phase c s x j z,vecMul_add,B]
  abel

end

/-! ## Parity from adjacent averages of the upper digits -/

section

open Tangent.Clique.Direct.Square (mix_score)

section

variable {X : Type}

def blend (F G : X → ProbComp Bool) :=
  Color.mix fun b : Bool ↦ if b then F else FirstStable.no G

theorem no_score [Fintype X] (P : ProbComp X) (F : X → ProbComp Bool) :
    score P (FirstStable.no F) = 1 - score P F := by
  rw [score,score,PartialSearch.event,PartialSearch.event]
  change expectation P (fun x ↦ accept (FirstStable.no F x)) =
    1 - expectation P (fun x ↦ accept (F x))
  simp only [FirstStable.complement,SquaredBias.expectation_sub,expectation_const]

theorem blend_eq [Fintype X] (P : ProbComp X) (F G : X → ProbComp Bool) :
    score P (blend F G) = 1/2 + (score P F - score P G)/2 := by
  rw [blend,mix_score,fair_coin true]
  simp [no_score]
  ring

end

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (c : Fin n)

def shifted (x : Ks) (j : ℕ) (F : Test) (z : R) :=
  Color.mix fun u : R ↦ fun X ↦ F (X + bump c x j (z + 2^(j+1)*u))

def one (x : Ks) (j : ℕ) (F : Test) (z : R) :=
  blend (shifted c x j F z) (shifted c x j F (z + 2^j))

def query (x : Ks) (j : ℕ) (F : Test) (v : R) :=
  blend (one c x j F v) (one c x j F 0)

theorem shifted_eq (χ : ProbComp R) (Z : Tag) (s x : Ks) (j : ℕ) (F : Test) (z : R) :
    score (given χ Z s) (shifted c x j F z) =
      avg k (j+1) (profile c χ Z s F) (z - 2^j*(countAt x s:R)) := by
  rw [shifted,mix_score]
  simp only [avg,move,sub_add_eq_add_sub]

theorem one_eq (χ : ProbComp R) (Z : Tag) (s x : Ks) (j : ℕ) (F : Test) (z : R) :
    score (given χ Z s) (one c x j F z) =
      1/2 + (-1:ℝ)^countAt x s * layer k j (profile c χ Z s F) z := by
  rw [one,blend_eq,shifted_eq,shifted_eq,← sub_add_eq_add_sub,
    ← DigitSlice.anti_nat,layer]
  linarith only [DigitSlice.two_parts k j (profile c χ Z s F) (z - 2^j*(countAt x s:R))]

theorem query_eq (χ : ProbComp R) (Z : Tag) (s x : Ks) (j : ℕ) (F : Test) (v : R) :
    score (given χ Z s) (query c x j F v) = 1/2 + (-1:ℝ)^countAt x s *
      ((layer k j (profile c χ Z s F) v - layer k j (profile c χ Z s F) 0)/2) := by
  rw [query,blend_eq,one_eq,one_eq]
  ring

theorem total (G : R → ℝ) (v : R) :
    (∑ j : Fin W, (layer k j G v - layer k j G 0)) = G v - G 0 := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun j ↦ layer k j G v),
    Fin.sum_univ_eq_sum_range (fun j ↦ layer k j G 0)]
  have hi := DigitSlice.periodic k 0 G 0 v
  rw [pow_zero,one_mul,zero_add] at hi
  simp only [layer,Finset.sum_range_sub (fun j ↦ avg k j G v),
    Finset.sum_range_sub (fun j ↦ avg k j G 0),DigitSlice.last,hi,sub_sub_sub_cancel_right]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstParity
