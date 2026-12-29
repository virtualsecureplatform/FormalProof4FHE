import FormalProof4FHE.LWE.GSWOneCircularShiftCoverSecurity

/-! # Conditional privacy with the entire LWE error tape fixed before mask sampling -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TapePrivacy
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
open FreeSet (aux)
open IntervalTriangle (Table signals)

open FirstParity (given)
open TableParity (Tags)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ColumnVariance (clean free delta)

open AdaptiveTranslate (offset)

/-! ## Averaging the masks with the entire error tape fixed -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "byKey" s:arg a:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n)
  a (binaryEmbed s ⬝ᵥ a))

noncomputable def maskMean (s : Ks) (f : Ys) (F : Test) : ℝ :=
  𝔼 A, accept (F (draw s f A))

theorem clean_mean (s : Ks) (f : Ys) (F : Test) :
    (𝔼 A, clean c h s F (draw s f A)) = maskMean s f F := by
  unfold clean
  rw [Finset.expect_comm]
  rw [← Finset.expect_const (ι := V) Finset.univ_nonempty (maskMean s f F)]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (byKey s a).1) _ _ fun A ↦
    congrArg (fun X ↦ accept (F X)) ?_
  refine Prod.ext rfl ?_
  simp only [draw,Prod.snd_add,Equiv.coe_addRight,vecMul_add,ColumnVariance.compatible]
  abel

theorem fixed (s : Ks) (f : Ys) (F : Test) :
    |maskMean s f F - maskMean s f (ColumnVariance.randomize c h F)| ≤
      𝔼 A, |delta c h s F (draw s f A)| := by
  refine le_trans ?_ (Finset.abs_expect_le _ (fun A ↦ delta c h s F (draw s f A)))
  simp only [delta,Finset.expect_sub_distrib,clean_mean,maskMean,ColumnVariance.random]
  exact le_rfl

noncomputable def gap (F G : Test) :=
  𝔼 s, expectation errs fun f ↦ |maskMean s (f+Z s) F - maskMean s (f+Z s) G|

theorem triangle (F G J : Test) : gap χ Z F J ≤ gap χ Z F G + gap χ Z G J := by
  unfold gap
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold expectation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) ENNReal.toReal_nonneg

theorem step_le (F : Test) :
    gap χ Z F (ColumnVariance.randomize c h F) ≤ ColumnVariance.deviation χ Z c h F := by
  unfold gap ColumnVariance.deviation
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [SampleHash.at_secret]
  unfold expectation
  exact Finset.sum_le_sum fun f _ ↦
    mul_le_mul_of_nonneg_left (fixed c h s _ F) ENNReal.toReal_nonneg

theorem compare (F G : Test) (he : ∀ X, free c h F X = free c h G X) :
    gap χ Z F G ≤ ColumnVariance.deviation χ Z c h F + ColumnVariance.deviation χ Z c h G := by
  refine (triangle χ Z F (ColumnVariance.randomize c h F) G).trans
    (add_le_add (step_le χ Z c h F) ?_)
  have hh : gap χ Z (ColumnVariance.randomize c h F) G =
      gap χ Z G (ColumnVariance.randomize c h G) := by
    simp only [gap,maskMean,ColumnVariance.random,he]
    simp_rw [abs_sub_comm (𝔼 A, free c h G (draw _ _ A))]
  rw [hh]
  exact step_le χ Z c h G

end

/-! ## Refreshing all columns and averaging over the response offsets -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "price" => FirstMask.price d n (width k)
local notation "Col" => Fin n

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "SetC" => Finset (Fin n)
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "reference" F:arg => score ($ᵗ BatchTranscript (ZMod (modulus k)) d n) F
local notation "read" T:arg z:arg F:arg =>
  (fun X ↦ F (X+AdaptiveTranslate.offset 1 T z))

theorem many {a : ℕ} {δ : ℝ}
    (hp : ∀ c : Col, ∀ F : Test, Mixture S F (price+a) → ColumnVariance.deviation χ Z c 1 F ≤ δ)
    (T : SetC) (z : Ys) (F : Test) (hf : Mixture S F a) :
    gap χ Z (read T z F) F ≤ T.card * (δ+δ) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : (offset 1 ∅ z : Tr) = 0 := by
      simp [offset]
      rfl
    simp [he,gap,expectation]
  | @insert j U hj ih =>
    have hm (U : SetC) : ColumnVariance.deviation χ Z j 1 (read U z F) ≤ δ :=
      hp j _ (ResponsePad.insert_cost _ hf)
    refine (triangle χ Z _ (read U z F) F).trans ?_
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((U.card:ℝ)*_)]
    exact add_le_add ((compare _ _ j 1 _ _
      (AdaptiveTranslate.erase j 1 U (fun _ : Unit ↦ z) hj F ())).trans
        (add_le_add (hm _) (hm _))) ih

theorem addition (s : Ks) (f : Ys) (z : Ys) (F : Test) :
    maskMean s (f + z) F = maskMean s f (read Finset.univ z F) := by
  refine Finset.expect_congr rfl fun A _ ↦ congrArg (fun X ↦ accept (F X)) ?_
  refine Prod.ext (by simp [offset,draw]) ?_
  simp [draw,offset,add_assoc]

theorem uniform (s : Ks) (f : Ys) (F : Test) :
    (𝔼 z : Ys, maskMean s (f+z) F) = reference F := by
  unfold maskMean
  rw [Finset.expect_comm]
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + f)) _ _ fun z ↦ ?_
  simp only [draw,Equiv.coe_addLeft,add_assoc]
  rfl

noncomputable def distance (F : Test) :=
  𝔼 s, expectation errs fun f ↦ |maskMean s (f + Z s) F - reference F|

theorem finite {a : ℕ} {δ : ℝ}
    (hp : ∀ c : Col, ∀ F : Test, Mixture S F (price+a) → ColumnVariance.deviation χ Z c 1 F ≤ δ)
    (F : Test) (hf : Mixture S F a) :
    distance χ Z F ≤ (n:ℝ)*(δ+δ) := by
  have hh (s : Ks) (f : Ys) :
      |maskMean s f F - reference F| ≤ 𝔼 z : Ys, |maskMean s f (read Finset.univ z F) - maskMean s f F| := by
    simp_rw [← addition]
    rw [abs_sub_comm,← uniform s f F]
    refine le_trans ?_ (Finset.abs_expect_le _ (fun z ↦ maskMean s (f+z) F - maskMean s f F))
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  have hu : distance χ Z F ≤ 𝔼 z : Ys, gap χ Z (read Finset.univ z F) F := by
    unfold distance gap
    rw [Finset.expect_comm]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    rw [← HelperEntropy.exchange]
    unfold expectation
    exact Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hh s _) ENNReal.toReal_nonneg
  refine hu.trans ?_
  simpa using Finset.expect_le_expect (s := Finset.univ)
    (fun z _ ↦ many χ Z hp Finset.univ z F hf)

end

/-! ## The complete error tape in the conditional security comparison -/

section

variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "reference" F:arg => score ($ᵗ BatchTranscript (ZMod (modulus k)) d n) F

theorem score_eq (s : Ks) (F : Test) :
    score (atKey s) F = expectation errs fun f ↦ maskMean s (f+Z s) F := by
  simp only [TableParity.fixed_score,maskMean,HelperEntropy.exchange]

theorem controls (F : Test) : TableMoment.mean χ Z F ≤ distance χ Z F := by
  unfold TableMoment.mean distance
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [score_eq]
  refine le_trans ?_ (NativeAux.abs_average errs
    (fun f ↦ maskMean s (f+Z s) F) (fun _ ↦ reference F))
  rw [expectation_const]

end

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "prodTags" => IntervalOrdinary.correction
local notation "Test" i:arg => Table i → ProbComp Bool

def Private (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : Test i, Mixture (signals i) F (P.eval i) →
      distance (χ i) (Z i) F ≤ δ i

theorem secure {Z : Tags} (hs : ColumnVariance.Private Z) : Private Z := by
  intro P
  obtain ⟨δ,hd,hp⟩ := hs (FirstMask.budget P)
  refine ⟨_,scaled (size^2) (negligible_ofReal_add hd hd),?_⟩
  filter_upwards [hp] with i hi
  have h0 := hi.1
  refine ⟨by positivity,fun F hf ↦ ?_⟩
  refine (finite _ _ (fun c G hg ↦ hi.2 c 1 G
    (TableMoment.grow hg (CleanSample.budget_bound i P))) F hf).trans ?_
  rw [Polynomial.eval_pow,size_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ExtraPrivacy.count i) (by positivity)

theorem forget {Z : Tags} (hs : Private Z) : TableParity.Private Z := by
  apply TableMoment.forget
  intro P F hf
  obtain ⟨δ,hd,hp⟩ := hs P
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hp] with i hi
  exact ENNReal.ofReal_le_ofReal ((controls _ _ _).trans (hi.2 _ (hf i)))

theorem ordinary (hl : regular) : Private 0 := secure (ColumnVariance.ordinary hl)

theorem private_iff {Z : Tags} (hz : ExtraPrivacy.Few Z) :
    TableParity.Private Z ↔ Private Z :=
  ⟨fun hp ↦ secure (ColumnVariance.secure (ExtraPrivacy.safe hz hp)),forget⟩

theorem triangle_iff : IntervalTriangle.Private ↔ Private prodTags :=
  private_iff ExtraPrivacy.quadratic

end

/-! ## Selecting the observer using both the secret and the entire error tape -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "reference" F:arg => score ($ᵗ BatchTranscript (ZMod (modulus k)) d n) F

variable {L : Type} [Fintype L]

noncomputable def selected (t : Ks → (Ys) → L) (F : L → Test) :=
  𝔼 s, expectation errs fun f ↦
    |maskMean s (f+Z s) (F (t s f)) - reference (F (t s f))|

theorem list {δ : ℝ} (t : Ks → (Ys) → L) (F : L → Test)
    (hp : ∀ l, distance χ Z (F l) ≤ δ) :
    selected χ Z t F ≤ (Fintype.card L:ℝ) * δ := by
  have hc : selected χ Z t F ≤ ∑ l, distance χ Z (F l) := by
    unfold distance selected
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    unfold expectation
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun l ↦ |maskMean s (f+Z s) (F l) - reference (F l)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (t s f))) ENNReal.toReal_nonneg
  exact hc.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hp l))

end
section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "R" i:arg => ZMod (modulus (FreeSet.index i))
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "Test" i:arg => Table i → ProbComp Bool

theorem choices {Z : Tags} (hs : Private Z) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (L : Type) (_ : Fintype L), Fintype.card L ≤ Q.eval i →
        ∀ (t : Bits (d i) → (Cols i → R i) → L) (F : L → Test i),
          (∀ l, Mixture (signals i) (F l) (P.eval i)) →
            selected (χ i) (Z i) t F ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := hs P
  refine ⟨_,scaled Q hd,?_⟩
  filter_upwards [hp] with i hi
  have h0 := hi.1
  refine ⟨by positivity,fun L _ hc t F hf ↦ ?_⟩
  refine (list _ _ t F (fun l ↦ hi.2 _ (hf l))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h0

end

end FormalProof4FHE.LWE.GSWOneCircular.TapePrivacy
