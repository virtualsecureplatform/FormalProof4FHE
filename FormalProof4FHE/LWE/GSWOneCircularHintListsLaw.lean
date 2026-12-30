import FormalProof4FHE.LWE.GSWOneCircularHintAgreementList

/-! # Calibrated success bounds on a list of hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintLists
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
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open TriangleCenter (yes)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open OrderRank (chooseTest)

open SignedError (symmetric)
open PairSyndrome (hint)

open HintAgreement (judge conditional)

/-! ## A calibration coin for testing lists of hints -/

section

/-! ## Calibrating the acceptance probability independently of the supplied table -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "src" => IntervalTriangle.source k
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "Lists" l:arg => Fin l → Bits (Nat.choose (aux k) 2)

noncomputable def ticket (r : ℕ) (F : offer) :=
  src >>= HintVote.orient (HintVote.polarity k r F) (TriangleWeak.reader k r F)

theorem chance (r : ℕ) (F : offer) : yes (ticket k r F) = HintVote.target k r F :=
  HintVote.decision src _ _

noncomputable def calibrated (r : ℕ) (F : offer) (D : Test) : Test :=
  chooseTest (ticket k r F) (fun b X ↦ if b then D X else ($ᵗ Bool))

theorem cost_bound (r : ℕ) (F : offer) {D : Test} {p : ℕ} (h : Mixture T D p) :
    Mixture T (calibrated k r F D) p := by
  apply OrderRank.choose_size
  intro a
  cases a
  · exact VoteCurve.constant _ _ _
  exact h

theorem formula (r : ℕ) (F : offer) (D : Test) (h : Rows) :
    conditional k h (calibrated k r F D) =
      HintVote.target k r F * conditional k h D + (1 - HintVote.target k r F)/2 := by
  let K (b : Bool) (X : Tr) := if b then D ((SingleHint.decode k h).symm X) else ($ᵗ Bool)
  change score quad (fun X ↦ ticket k r F >>= fun b ↦ K b X) = _
  unfold Extrapolate.score
  rw [probOutput_bind_bind_swap]
  change yes (ticket k r F >>= fun b ↦ quad >>= K b) = _
  rw [VoteCurve.bool_bind,chance]
  have he : yes (quad >>= K false) = yes ($ᵗ Bool) := by
    simp only [yes,PartialSearch.event,K,Bool.false_eq_true,↓reduceIte,expectation_const]
  rw [he,show yes ($ᵗ Bool) = 1/2 by norm_num [yes,probOutput_uniformSample]]
  change HintVote.target k r F * conditional k h D + (1-HintVote.target k r F)*(1/2) = _
  ring

noncomputable def answer (r : ℕ) (F : offer) {l : ℕ} (A : Lists l) :=
  calibrated k r F (judge k r F A)

theorem size_bound (r : ℕ) (P Q : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) {l : ℕ} (A : Lists l) (hl : l ≤ Q.eval k) :
    Mixture T (answer k r F A) ((HintAgreement.price r P Q).eval k) :=
  cost_bound k r F (HintAgreement.polynomial k r P Q F hf A hl)

end

end

/-! ## Per-input errors for prediction of hint-list membership -/

section

/-! ## Conditional errors without averaging over the query -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Lists" l:arg => Fin l → Bits (Nat.choose (aux k) 2)

variable {l : ℕ}

noncomputable def win (h : Rows) (A : Lists l) (D : Test) :=
  if h ∈ Set.range A then conditional k h D else 1 - conditional k h D

theorem error (h : Rows) (A : Lists l) (D : Test) :
    0 ≤ 1-win k h A D := by
  have he : conditional k h D ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  unfold win
  split <;> linarith [he.1,he.2]

theorem mix (r : ℕ) (F : offer) (h : Rows) (A : Lists l) :
    1-win k h A (answer k r F A) =
      HintVote.target k r F * (1-win k h A (judge k r F A)) +
        (1-HintVote.target k r F)/2 := by
  simp only [win,answer,formula]
  split <;> ring

theorem raw {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (hp : 0 ≤ δ) (h : Rows) (A : Lists l) :
    1-win k h A (judge k r F A) ≤
      ((n:ℝ)+2*l)*(1-TriangleWeak.outcome k r F+δ) := by
  have he : 0 ≤ 1-TriangleWeak.outcome k r F+δ := by linarith [HintVote.bound k r F]
  unfold win
  split
  next ha =>
    exact (HintAgreement.contains k hb h A ha).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he)
  next ha =>
    rw [sub_sub_cancel]
    have hu := HintAgreement.misses k hb h A ha
    rw [← mul_assoc,mul_comm _ (2:ℝ)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he)

theorem finite (hv : B ≤ v) {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (hp : 0 ≤ δ) (h : Rows) (A : Lists l) :
    1-win k h A (answer k r F A) ≤
        ((n:ℝ)+2*l+1)*(1-TriangleWeak.outcome k r F+δ) ∧
      1-TriangleWeak.outcome k r F ≤
        4*(1-win k h A (answer k r F A)) + TriangleWeak.drift k r := by
  have he := HintVote.difference k r F
  have hn := HintPattern.limits k r F
  have hi : 0 ≤ HintVote.target k r F := by rw [← chance]; exact (VoteCurve.unit _).1
  have hz := error k h A (judge k r F A)
  rw [mix]
  constructor
  · have ht := (mul_le_of_le_one_left hz hn.1).trans (raw k hb hp h A)
    linarith [hn.1,hn.2]
  have ht := (abs_le.mp (HintVote.balance k hv r F)).2
  linarith [mul_nonneg hi hz]

end

end

/-! ## Averaging over arbitrary distributions of true hints and lists -/

section

/-! ## Only the table sampler given the hint is prescribed -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "Lists" l:arg => Fin l → Bits (Nat.choose (aux k) 2)
local notation "Query" l:arg => Bits (Nat.choose (aux k) 2) × (Fin l → Bits (Nat.choose (aux k) 2))

variable {l : ℕ}

noncomputable def success (μ : ProbComp (Query l)) (D : (Lists l) → Table k → ProbComp Bool) :=
  expectation μ fun z ↦ win k z.1 z.2 (D z.2)

theorem law (hv : B ≤ v) {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (hp : 0 ≤ δ) (μ : ProbComp (Query l)) :
    1-success k μ (answer k r F) ≤
        ((n:ℝ)+2*l+1)*(1-TriangleWeak.outcome k r F+δ) ∧
      1-TriangleWeak.outcome k r F ≤
        4*(1-success k μ (answer k r F)) + TriangleWeak.drift k r := by
  let f (z : Query l) := 1-win k z.1 z.2 (answer k r F z.2)
  have he : expectation μ f = 1-success k μ (answer k r F) := by
    unfold f success
    rw [SquaredBias.expectation_sub,expectation_const]
  rw [← he]
  constructor
  · conv_rhs => rw [← expectation_const μ (((n:ℝ)+2*l+1)*(1-TriangleWeak.outcome k r F+δ))]
    exact Span.mono_E μ fun z ↦ (finite k hv hb hp z.1 z.2).1
  conv_lhs => rw [← expectation_const μ (1-TriangleWeak.outcome k r F)]
  rw [← expectation_const_mul]
  conv_rhs => rhs; rw [← expectation_const μ (TriangleWeak.drift k r)]
  rw [← expectation_add]
  exact Span.mono_E μ fun z ↦ (finite k hv hb hp z.1 z.2).2

theorem enlarge {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ) :
    HintPattern.Bound k r F (max δ 0) := by
  intro c
  have h := le_max_left δ 0
  exact ⟨((hb c).1).trans (by linarith),fun p hp ↦ ((hb c).2 p hp).trans (by linarith)⟩

noncomputable def countBound (Q : Polynomial ℕ) := size^2 + 2*Q + 1

theorem count_le (Q : Polynomial ℕ) (hl : l ≤ Q.eval k) :
    (n:ℝ)+2*l+1 ≤ ((countBound Q).eval k : ℕ) := by
  simp only [countBound,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  exact_mod_cast Nat.add_le_add_right (Nat.add_le_add (SumVotes.columns k)
    (Nat.mul_le_mul_left 2 hl)) 1

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintLists
