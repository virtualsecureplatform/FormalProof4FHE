import FormalProof4FHE.LWE.GSWOneCircularSampleHashComparison

/-! # Exact extra samples against joint circuits at a finite parameter -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExtraCircuit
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
open FirstSample (gap)

open FixedBlock (fixed)

open ResponsePad (blind translated)

open FirstSample (put)
open Sketch (accept)

open DigitSlice (avg)

open CleanSample (tune)
open LowInnerProduct (reveal)

open SeedBudget (digits)

open LabelledHash (Coins)
open CleanSample (candidate)

open SampleHash (coefficients body mask simulate guess pad high Short Room loss)
open ExtraSample (inputs)

/-! ## Computing the extra combination in the second input -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "Words" => Coins n p
local notation "pairSig" => inputs k d n
local notation "unitCost" => scaleCost (width k) + adder (width k)
local notation "wordFee" => (n+1)*(scaleCost (width k) + adder (width k))
theorem row (x : Words) (f : Tr → Ys) (hf : ∀ i, Has S W (fun X ↦ f X i) 0) :
    Has S W (fun X ↦ body (f X) x) (n * unitCost) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hs := sum hq (fun i X ↦ coefficients x i * f X i)
    (fun i ↦ times hq (hf i) _) Finset.univ
  simpa only [Finset.card_univ,Fintype.card_fin,zero_add,scaleCost,body,dotProduct,
    mul_comm (coefficients x _)] using hs

def extra (x : Words) (z α : R) (X : Tr) : Tr :=
  embed (α • mask X.1 x) (α * (body X.2 x - z))

theorem packed (x : Words) (z α : R) :
    BatchSize S W (extra c x z α) wordFee := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    by_cases e : j = c
    · subst j
      simp only [extra,put,updateCol_self,Pi.smul_apply,smul_eq_mul]
      have h := row x (fun X : Tr ↦ X.1 i) (input.mask i)
      exact (times hq h α).budget (by rw [Nat.add_mul,one_mul]; unfold scaleCost; omega)
    simp only [extra,put,updateCol_ne e]
    exact (constant 0).budget (Nat.zero_le _)
  intro j
  by_cases e : j = c
  · subst j
    simp only [extra,put,Function.update_self,sub_eq_add_neg]
    have h := row x (fun X : Tr ↦ X.2) input.body
    exact (times hq (plus hq h (constant (-z))) α).budget
      (by rw [Nat.add_mul,one_mul]; unfold scaleCost; omega)
  simp only [extra,put,Function.update_of_ne e]
  exact (constant 0).budget (Nat.zero_le _)

theorem pair {a b : ℕ} {D : Joint} (hf : Mixture pairSig D a) {F : Tr → Tr}
    (hp : BatchSize S W F b) :
    Mixture S (fun X ↦ D (X,F X)) ((d+1)*n*W*b+a) := by
  have ht := NativeCoupled.pair (fun X : Tr ↦ X) F (bundle input) (bundle hp)
  simp only [mul_zero,zero_add] at ht
  exact NativeCoupled.compose _ ht hf

theorem pin {a : ℕ} {D : Joint} (hf : Mixture pairSig D a) (Y : Tr) :
    Mixture S (fun X ↦ D (X,Y)) a := by
  have h : BatchSize S W (fun _ ↦ Y) 0 := ⟨fun _ _ ↦ constant _,fun _ ↦ constant _⟩
  simpa only [mul_zero,zero_add] using pair hf h

end

/-! ## Circuit bounds for error guessing and response padding -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "fee" a:arg => FirstMask.gates d n (width k) a
local notation "price" => FirstMask.price d n (width k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "arm" a:arg => Fin (2*a+1)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "Words" => Coins n p
local notation "pairSig" => inputs k d n
local notation "wordFee" => (n+1)*(scaleCost (width k) + adder (width k))
local notation "bill" a:arg => (n+1)*FirstMask.price d n (width k) + a
theorem fitted (x : Words) (z α : R) {a : ℕ} {D : Joint} (hf : Mixture pairSig D a) :
    Mixture S (fun X ↦ D (X,extra c x z α X)) (bill a) := by
  have he : (d+1)*n*W*wordFee = (n+1)*price := by unfold FirstMask.price; ring
  rw [← he]
  exact pair hf (packed c x z α)

theorem guess_fit (x : Words) (z : R) (B : ℕ) {a : ℕ} {D : Joint} (hf : Mixture pairSig D a) :
    Mixture S (simulate c x z (guess c B D)) (bill a) := by
  let test (j : arm B) (y : R) (X : Tr) :=
    D (X,extra c x (z + candidate B j) (CleanSample.odd y) X)
  have ht : simulate c x z (guess c B D) =
      Color.mix (fun j : arm B ↦ Color.mix (test j)) := by
    funext X
    simp only [simulate,guess,tune,Color.mix,Function.comp_apply,CleanSample.adjust_put,test,
      extra,sub_add_eq_sub_sub]
  rw [ht]
  apply JointCompression.mixture ($ᵗ arm B) (D := fun j ↦ Color.mix (test j))
  exact fun j ↦ JointCompression.mixture ($ᵗ R) (D := test j) (fun _ ↦ fitted c _ _ _ hf)

theorem pad_fit (x : Words) (z h : R) (B : ℕ) {a : ℕ} {D : Joint} (hf : Mixture pairSig D a) :
    Mixture S (simulate c x z (pad c h (guess c B D))) (bill a) := by
  have ht : simulate c x z (pad c h (guess c B D)) =
      Color.mix (fun y : R ↦ simulate c x (z - h*y) (guess c B D)) := by
    funext X
    simp only [simulate,pad,blind,Color.mix,translated,ResponsePad.rotate,sub_sub_eq_add_sub,
      add_sub_right_comm]
  rw [ht]
  exact JointCompression.mixture ($ᵗ R)
    (D := fun y ↦ simulate c x (z - h*y) (guess c B D)) (fun _ ↦ guess_fit c _ _ B hf)

theorem mean {a : ℕ} {ε : ℝ}
    (hs : ∀ G : Tests, (∀ x, Mixture S (G x) (fee a)) → TableMoment.second (given χ Z) G ≤ ε)
    {F : Test} (hf : Mixture S F a) :
    TableMoment.mean χ Z F ≤ 2 * (W:ℝ) * Real.sqrt ε := by
  have h := (TableMoment.mean_sq χ Z F).trans
    (mul_le_mul_of_nonneg_left (hs _ (TableParity.pinned hf)) (sq_nonneg _))
  exact (Real.le_sqrt_of_sq_le h).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)])

end

/-! ## The exact joint reader and its high and low digits -/

section

variable {k d n p u B r : ℕ}
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod (modulus k)
local notation "Reader" => (Fin d → ZMod (modulus k)) → ZMod (modulus k) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "step" l:arg => (2:ZMod (modulus k))^l

def read (D : Joint) : Reader := fun a y X ↦ D (X,embed a y)

noncomputable def known (s : Ks) (D : Joint) :=
  𝔼 a : V, score (atKey s) (read c D a (form s a))

noncomputable def deviation (D : Joint) :=
  𝔼 s, |known χ Z c s D - reveal χ Z (read c D) s 0|

theorem genuine (D : Joint) :
    accept (ExtraSample.addSample χ Z c true D) = 𝔼 s, known χ Z c s D := by
  simp only [ExtraSample.addSample,ite_true,known,read,score,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange (given _ _ _),Finset.expect_const Finset.univ_nonempty]

theorem other (D : Joint) :
    accept (ExtraSample.addSample χ Z c false D) = 𝔼 s, reveal χ Z (read c D) s 0 := by
  simp only [ExtraSample.addSample,Bool.false_eq_true,ite_false,reveal,LowInnerProduct.profile,
    avg,pow_zero,one_mul,score,read,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange (given _ _ _)]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun a _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.addLeft (form s a)) _ _ fun _ ↦ rfl

theorem control (D : Joint) : ExtraSample.gap χ Z c D ≤ deviation χ Z c D := by
  rw [ExtraSample.gap,genuine,other,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem high_eq (s : Ks) (D : Joint) (j : ℕ) :
    expectation (atKey s) (high c (step j) s D) =
      known χ Z c s D - reveal χ Z (read c D) s j := by
  unfold high
  simp only [add_zero,CleanSample.average,ResponsePad.rotate,known,reveal,
    LowInnerProduct.profile,avg,read,score,Sketch.accept,PartialSearch.event,
    HelperEntropy.exchange (given _ _ _),SquaredBias.expectation_sub,
    Finset.expect_sub_distrib]

theorem divide (D : Joint) (j : ℕ) :
    deviation χ Z c D ≤ (𝔼 s, |expectation (atKey s) (high c (step j) s D)|) +
      𝔼 s, |reveal χ Z (read c D) s j - reveal χ Z (read c D) s 0| := by
  simp only [high_eq]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ abs_sub_le _ _ _

end

/-! ## A finite conditional bound for the entire extra scalar -/

section

variable {k d n p u B r : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "price" => FirstMask.price d n (width k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "Words" => Coins n p
local notation "pairSig" => inputs k d n
local notation "bill" a:arg => (n+1)*FirstMask.price d n (width k) + a
def cost (d n w a : ℕ) :=
  FirstMask.gates d n w ((n+1)*FirstMask.price d n w+a)

noncomputable def error (w p u B r L : ℕ) (ε : ℝ) :=
  ((2*B+1:ℕ):ℝ) * (2*L * (2 * (w:ℝ) * Real.sqrt ε) + 4 * loss p u B) +
    (3 * 2^(r+1):ℝ) * Real.sqrt ε

theorem bound {a b L : ℕ} (hz : Short Z p L) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) (hb : ∀ f ∈ support errs,
      ∀ x : Words, (mag (body f x)).natAbs ≤ B) (ha : cost d n W a ≤ b)
    {ε : ℝ} (hs : ∀ G : Tests, (∀ x, Mixture S (G x) b) → TableMoment.second (given χ Z) G ≤ ε)
    (D : Joint) (hf : Mixture pairSig D a) :
    deviation χ Z c D ≤ error W p u B r L ε := by
  have hm (F : Test) (hF : Mixture S F (bill a)) :
      TableMoment.mean χ Z F ≤ 2 * (W:ℝ) * Real.sqrt ε :=
    mean χ Z (fun G hg ↦ hs G (fun x ↦ TableMoment.grow (hg x) ha)) hF
  have ht : a ≤ b := le_trans (by unfold cost FirstMask.gates; omega) ha
  refine (divide χ Z c D (r+1)).trans (add_le_add ?_ ?_)
  · exact SampleHash.comparison χ Z c hz hw hr hB (dvd_refl _) hb D
      (fun x v ↦ hm _ (guess_fit c x v B hf))
      (fun x v ↦ hm _ (pad_fit c x v _ B hf))
  exact LowInnerProduct.low χ Z (read c D)
    (fun y z ↦ TableMoment.grow (pin hf (embed y z)) ht) hs (r+1)

theorem gap {a b L : ℕ} (hz : Short Z p L) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) (hb : ∀ f ∈ support errs,
      ∀ x : Words, (mag (body f x)).natAbs ≤ B) (ha : cost d n W a ≤ b)
    {ε : ℝ} (hs : ∀ G : Tests, (∀ x, Mixture S (G x) b) → TableMoment.second (given χ Z) G ≤ ε)
    (D : Joint) (hf : Mixture pairSig D a) :
    ExtraSample.gap χ Z c D ≤ error W p u B r L ε :=
  (control χ Z c D).trans (bound χ Z c hz hw hr hB hb ha hs D hf)

end

/-! ## The full uniform joint comparison at fixed secrets -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "fee" a:arg => FirstMask.gates d n (width k) a
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "Words" => Coins n p
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "pairSig" => inputs k d n

noncomputable def reference (D : Joint) := 𝔼 a : V, 𝔼 y : R, score ideal (read c D a y)

noncomputable def joint (D : Joint) :=
  𝔼 s, |known χ Z c s D - reference c D|

theorem independent (s : Ks) (D : Joint) :
    reveal χ Z (read c D) s 0 = 𝔼 a : V, 𝔼 y : R, score (atKey s) (read c D a y) := by
  simp only [reveal,LowInnerProduct.profile,avg,pow_zero,one_mul]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addLeft (form s a)) _ _ fun _ ↦ rfl

theorem second {a b : ℕ} (ha : cost d n W a ≤ b)
    {ε : ℝ} (hs : ∀ G : Tests, (∀ x, Mixture S (G x) b) → TableMoment.second (given χ Z) G ≤ ε)
    (D : Joint) (hf : Mixture pairSig D a) :
    (𝔼 s, |reveal χ Z (read c D) s 0 - reference c D|) ≤ 2 * (W:ℝ) * Real.sqrt ε := by
  simp only [independent,reference,← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine le_trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := V)) _).le
  refine Finset.expect_le_expect fun a' _ ↦ ?_
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine le_trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := R)) _).le
  refine Finset.expect_le_expect fun y _ ↦ ?_
  have hb : fee a ≤ b := le_trans (by unfold cost FirstMask.gates; omega) ha
  exact mean χ Z (fun G hg ↦ hs G (fun i ↦ TableMoment.grow (hg i) hb)) (pin hf (embed a' y))

theorem entire {a b L : ℕ} (hz : Short Z p L) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) (hb : ∀ f ∈ support errs,
      ∀ x : Words, (mag (body f x)).natAbs ≤ B) (ha : cost d n W a ≤ b)
    {ε : ℝ} (hs : ∀ G : Tests, (∀ x, Mixture S (G x) b) → TableMoment.second (given χ Z) G ≤ ε)
    (D : Joint) (hf : Mixture pairSig D a) :
    joint χ Z c D ≤ error W p u B r L ε + 2 * (W:ℝ) * Real.sqrt ε := by
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (reveal χ Z (read c D) s 0) _).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (bound χ Z c hz hw hr hB hb ha hs D hf) (second χ Z c ha hs D hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExtraCircuit
