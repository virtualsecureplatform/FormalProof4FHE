import FormalProof4FHE.LWE.GSWOneCircularCleanSampleSecurity

/-! # A parity witness for one exposed digit of a random inner product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LowInnerProduct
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

open FirstParity (given)
open Tangent.Clique.Direct.Square (mix_score)

open NativeDiagonal (probe)
open DigitSlice (avg layer)
open NativeMeasure (countAt)

/-! ## Approximating an exact inner product at low precision -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)
local notation "Reader" => (Fin d → ZMod (modulus k)) → ZMod (modulus k) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "half" => (1/2:ℝ)
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s

def moved (j : ℕ) (a : V) (x : Ks) : V := a - (2:R)^j • binaryEmbed x

def question (F : Reader) (j l : ℕ) (a : V) (z : R) (x : Ks) : Test :=
  Color.mix fun u : R ↦ F (moved j a x) (z + 2^l*u)

noncomputable def witness (F : Reader) (j l : ℕ) (a : V) (z : R) (s : Ks) :=
  probe s (fun x ↦ score (atKey s) (question F j l a z x) - half)

noncomputable def profile (F : Reader) (s : Ks) (a : V) (y : R) :=
  score (atKey s) (F a y)

noncomputable def reveal (F : Reader) (s : Ks) (l : ℕ) :=
  𝔼 a : V, avg k l (profile χ Z F s a) (binaryEmbed s ⬝ᵥ a)

theorem query (F : Reader) (j l : ℕ) (a : V) (z : R) (x s : Ks) :
    score (atKey s) (question F j l a z x) =
      avg k l (profile χ Z F s (moved j a x)) z := by
  rw [question,mix_score]
  rfl

theorem different (F : Reader) (j : ℕ) (a : V) (z : R) (s : Ks) :
    witness χ Z F j (j+1) a z s - witness χ Z F j j a z s =
      𝔼 x : Ks, layer k j (profile χ Z F s (moved j a x)) (z-2^j*(countAt x s:R)) := by
  rw [witness,witness,probe,probe,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [← mul_sub,sub_sub_sub_cancel_right,query,query,DigitSlice.anti_nat,
    NativeDiagonal.signs,FirstParity.sign,layer]

theorem change (F : Reader) (s : Ks) (j : ℕ) :
    reveal χ Z F s (j+1) - reveal χ Z F s j =
      𝔼 a : V, (witness χ Z F j (j+1) a (binaryEmbed s ⬝ᵥ a) s -
        witness χ Z F j j a (binaryEmbed s ⬝ᵥ a) s) := by
  simp only [different]
  rw [Finset.expect_comm,reveal,reveal,← Finset.expect_sub_distrib]
  symm
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  refine Fintype.expect_equiv (Equiv.subRight ((2:R)^j • (binaryEmbed x : V))) _ _ fun a ↦ ?_
  simp only [Equiv.subRight_apply,dotProduct_sub,dotProduct_smul,FirstParity.dot,smul_eq_mul,
    layer,moved]

end

/-! ## Charging the low residue selected by the unknown key -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "S" => batch (modulus k) d n (width k)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)
local notation "Reader" => (Fin d → ZMod (modulus k)) → ZMod (modulus k) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

theorem residue (F : Reader) (j l : ℕ) (a : V) (z : R) (s : Ks) :
    witness χ Z F j l a z s =
      witness χ Z F j l a ((z.val % 2^l : ℕ) : R) s := by
  have hz : ((z.val % 2^l : ℕ) : R) + 2^l*((z.val/2^l : ℕ) : R) = z := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using
      congrArg (fun i : ℕ ↦ (i:R)) (Nat.mod_add_div z.val (2^l))
  rw [witness,witness]
  refine congrArg (probe s) (funext fun x ↦ ?_)
  rw [query,query,← DigitSlice.periodic k l _ ((z.val % 2^l : ℕ) : R)
    ((z.val/2^l : ℕ) : R),hz]

theorem choose (L : ℕ) (g : Ks → Fin L → ℝ) (z : Ks → Fin L) {ε : ℝ}
    (hg : ∀ j, (𝔼 s, |g s j|) ≤ ε) :
    (𝔼 s, |g s (z s)|) ≤ (L:ℝ) * ε := by
  have ht (s : Ks) : |g s (z s)| ≤ ∑ i, |g s i| :=
    Finset.single_le_sum (f := fun i ↦ |g s i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (z s))
  refine (Finset.expect_le_expect fun s _ ↦ ht s).trans ?_
  rw [Finset.expect_sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hg j)

theorem selected (F : Reader) {a : ℕ} (hf : ∀ u z, Mixture S (F u z) a) {ε : ℝ}
    (hs : ∀ G : Tests, (∀ x, Mixture S (G x) a) → TableMoment.second (given χ Z) G ≤ ε)
    (j l : ℕ) (u : V) (z : Ks → R) :
    (𝔼 s, |witness χ Z F j l u (z s) s|) ≤ ((2^l:ℕ):ℝ) * Real.sqrt ε := by
  conv_lhs =>
    arg 2
    ext s
    rw [residue χ Z F j l u (z s)]
  refine choose (2^l) (fun s i ↦ witness χ Z F j l u i.val s)
    (fun s ↦ ⟨(z s).val % 2^l,Nat.mod_lt _ (by positivity)⟩) ?_
  intro i
  let G := question F j l u (i.val : R)
  have hh : ∀ x, Mixture S (G x) a := fun x ↦
    JointCompression.mixture ($ᵗ R)
      (D := fun v ↦ F (moved j u x) (i.val + 2^l*v)) (fun _ ↦ hf _ _)
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs]
  exact (TableMoment.expectation_sq (given χ Z) G).trans (hs G hh)

end

end FormalProof4FHE.LWE.GSWOneCircular.LowInnerProduct
