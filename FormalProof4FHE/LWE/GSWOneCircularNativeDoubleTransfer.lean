import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleGame

/-! # Resampling the secret image at the intermediate scale -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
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

open NativePad (base depth length Sample Test Fits Efficient markBatch masked hint input encode
  slice offset test trial transform error convert given missing rate overhead)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBias (uniform_average iid_average)

/-! ## A fixed-secret projection at the intermediate scale -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Lows" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "μ" => ProbComp.sampleIID (count k)
  (NativeBias.coins (dimension (atRoot k))
    (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (simulate dither takeRows correlated independentMean)
open LeftoverHash (binarySubsetSum)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def model (hk : scaleOK) (s : Ks) : ProbComp Obs := do
  let c ← $ᵗ Lows
  let x ← μ
  let T ← $ᵗ (Tmat)
  let b ← $ᵗ (im)
  let e ← tape
  return simulate k hk c x T e (binarySubsetSum T s + dither b)

def Transfer (hk : scaleOK) (a : ℕ) (δ : ℝ) :=
  ∀ (s : Ks) (G : Check), Mixture Wires G a →
    |score (raw k s) G - score (model k hk s) G| ≤ δ

theorem transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ hi, Transfer i hi (P.eval i) (δ i) := by
  let J := (HelperEntropy.work P).comp (Polynomial.X^2)
  choose G hg hm using fun j ↦ Amplify.best_circuit j dimension (J.eval j)
  let δ (j : ℕ) := cost dimension (atRoot j) (G (atRoot j))
  have hδ : negligible (fun i ↦ ENNReal.ofReal ((count i : ℝ) * δ i)) := by
    simpa only [rowPolynomial_eval] using scaled rowPolynomial (index_negligible (hl J G hg))
  refine ⟨_,negligible_ofReal_add hδ tax_small,?_⟩
  intro i hi s F hf
  obtain ⟨f,hf,he⟩ := fix F hf (raw i s) (model i hi s)
  refine he.trans ?_
  have ha := NativeBias.finite (m := count i) (d := dimension (atRoot i))
    (takeRows i) (modulus_split i hi) (radius i) (retries i)
    (narrowPrecision (atRoot i)) _ (narrow_support_bound (atRoot i)) s f
    (fun c e j x ↦ hm (atRoot i) _ (NativeBias.compile i P hi s hf c e j x))
  simp only [Extrapolate.delta,score,raw,Tangent.Twin.fixed,model,bind_assoc,
    PartialSearch.event,expectation_pure,Amplify.pure_flag,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact ha

noncomputable def dependent (hk : scaleOK) (B : Scores) (s : Ks) :=
  expectation (model k hk s) (fun X ↦ B X s)

noncomputable def independent (hk : scaleOK) (B : Scores) (s : Ks) :=
  𝔼 c : Lows, expectation μ fun x ↦ expectation tape fun e ↦
    𝔼 T, 𝔼 z, B (simulate k hk c x T e z) s

theorem dependent_eq (hk : scaleOK) (B : Scores) (s : Ks) :
    dependent k hk B s =
    𝔼 c : Lows, expectation μ fun x ↦ expectation tape fun e ↦
      correlated dither (fun T z ↦ B (simulate k hk c x T e z)) s := by
  simp only [dependent,model,Span.bind_E,expectation_pure,correlated,HelperEntropy.exchange,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool

open IntervalCover.Circuit.Gates.Decode (queryPoly)

theorem point_score (s : Ks) (G : Check) :
    point k s (fun X ↦ Pr[= true | G X].toReal) = score (raw k s) G := by
  simp only [point,encode,raw,Tangent.Twin.fixed,score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    bind_assoc,expectation_pure]

theorem point_table (s x : Ks) (F : Test k) :
    point k s (fun X ↦ table k F X x) =
    𝔼 t, 𝔼 C, score (raw k s) (NativePad.offset k F t C (hint k C t x)) := by
  simp only [point,table,response,HelperEntropy.exchange]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ point_score k s _

theorem dependent_table (hk : scaleOK) (s : Ks) (F : Test k) :
    dependent k hk (table k F) s =
    𝔼 t, 𝔼 C, score (model k hk s) (NativePad.offset k F t C (hint k C t s)) := by
  simp only [dependent,table,response,HelperEntropy.exchange,score,PartialSearch.event]

theorem sample_model (hk : scaleOK) {P : Polynomial ℕ} (F : Test k) (hf : Fits k F (P.eval k))
    {δ : ℝ} (h : Transfer k hk ((queryPoly P).eval k) δ) :
    |score (sample k id) F - 𝔼 s, dependent k hk (table k F) s| ≤ δ := by
  rw [sample_eq]
  refine uniform_average _ _ fun s ↦ ?_
  rw [point_table,dependent_table]
  exact uniform_average _ _ fun t ↦ uniform_average _ _ fun C ↦
    h s _ (NativePad.add_gates k P _ (hf C _) (markBatch k (masked k t)))

end

/-! ## Ordinary uniformity at the intermediate noise scale -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "mag" => LatticeCrypto.centeredRepr

open IntervalCover.Circuit.Gates.Decode (queryPoly)
local notation "narrowInput" => Tangent.Twin.fixed (narrow k) (count k)

theorem narrow_le : narrowPrecision k ≤ NativeBias.movement k := by
  have hn : narrowPrecision k ≤ N := by
    rw [dim_formula]
    exact (Nat.pow_le_pow_right (by unfold scale; omega) (by decide : 4 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hu : 0 < padding k := by unfold padding; positivity
  exact (hn.trans (Nat.le_mul_of_pos_right N hu)).trans (Nat.le_add_right _ _)

def perturb (F : Check) (e : Body) : Check := fun X ↦ F (X+(0,e))

theorem absorb (s : Ks) (F : Check) :
    |expectation tape (fun e ↦ score (narrowInput s) (perturb k F e)) -
      score (raw k s) F| ≤ tax k := by
  let J (A : Mask) (e : Body) (f : Body) :=
    Pr[= true | F (A,binaryEmbed s ᵥ* A + e + f)].toReal
  have hu : expectation tape (fun e ↦ score (narrowInput s) (perturb k F e)) =
      𝔼 A, expectation thin fun e ↦ expectation tape (J A e) := by
    simp only [score,Tangent.Twin.fixed,PartialSearch.event,bind_assoc,expectation_pure,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      perturb,Prod.mk_add_mk,add_zero,HelperEntropy.exchange]
    exact Finset.expect_congr rfl fun A _ ↦ Amplify.swapE _ _ _
  rw [hu,← point_score,point]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← expectation_const thin (expectation tape (fun e ↦ Pr[= true | F (encode k s A e)].toReal))]
  refine iid_average _ _ _ fun e he ↦ ?_
  have hb (j : Fin M) : (mag (e j)).natAbs ≤ NativeBias.movement k :=
    (narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
      _ _ e he j)).trans (narrow_le k)
  have h := Affine.Lossy.flood (radius k) (retries k) _ (binaryEmbed s ᵥ* A) e hb
    (fun y ↦ F (A,y))
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans h
  rw [PartialSearch.event,PartialSearch.event] at ht
  exact ht

theorem uniform_perturb (F : Check) (e : Body) :
    score unif (perturb k F e) = score unif F := by
  simp only [score,perturb,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight ((0,e) : Obs)) _ _ fun _ ↦ rfl

theorem raw_uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ i, ∀ (F : HelperEntropy.Observation i → ProbComp Bool),
      Mixture (HelperEntropy.signals i) F (P.eval i) →
      (𝔼 s, |score (raw i s) F - score ($ᵗ (HelperEntropy.Observation i)) F|) ≤ δ i := by
  obtain ⟨δ,hδ,ht⟩ := NativePad.short_secure hl (queryPoly P) 1
  refine ⟨_,negligible_ofReal_add tax_small hδ,?_⟩
  intro i F hf
  let g s e := score (Tangent.Twin.fixed (narrow i) (count i) s) (perturb i F e)
  let u := score ($ᵗ (HelperEntropy.Observation i)) F
  let law := ProbComp.sampleIID (count i) (noise i)
  have ha : (𝔼 s, |expectation law (g s) - u|) ≤ δ i := by
    have hb := NativeBias.mean_law i (a := δ i) law (fun e s ↦ g s e) (fun _ _ ↦ u)
    simp only [expectation_const] at hb
    refine hb (fun e ↦ ?_)
    have hx := ht i Unit (by simp) (fun _ ↦ ()) (fun _ ↦ perturb i F e)
      (fun _ ↦ NativePad.add_gates i P F hf (0,e))
    simp_rw [uniform_perturb] at hx
    exact hx
  refine le_trans ?_ (add_le_add (Finset.expect_le Finset.univ_nonempty
    (fun s _ ↦ absorb i s F)) ha)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [abs_sub_comm _ (score (raw i s) F)]
  exact abs_sub_le _ _ _

end

/-! ## Uniformity when the projected secret is independently resampled -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Lows" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "μ" => ProbComp.sampleIID (count k)
  (NativeBias.coins (dimension (atRoot k))
    (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Wide" => ((k+1)^5 ≤ HelperEntropy.remaining k)
local notation "Budget" => NativeHints.budget k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open NativeBias (simulate dither mean_uniform mean_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
local notation "toll" => NativeHints.loss k

/-- Sum the error over the remaining independent sampler coins. -/
theorem control (hk : scaleOK) (B : Scores) {δ : ℝ}
    (h : ∀ c x e, NativeHybrid.error k dither
      (fun T z ↦ B (simulate k hk c x T e z)) ≤ δ) :
    (𝔼 s, |dependent k hk B s - independent k hk B s|) ≤ δ := by
  simp_rw [dependent_eq]
  unfold independent
  refine mean_uniform k _ _ fun c ↦ mean_law k _ _ _ fun x ↦ mean_law k _ _ _ fun e ↦ ?_
  exact h c x e

def neutral (hk : scaleOK) : ProbComp Obs := do
  let c ← $ᵗ Lows
  let x ← μ
  let e ← tape
  let T ← $ᵗ (Tmat)
  let z ← $ᵗ (im)
  return simulate k hk c x T e z

theorem independent_eq (hk : scaleOK) (B : Scores) (s : Ks) :
    independent k hk B s = expectation (neutral k hk) (fun X ↦ B X s) := by
  simp only [independent,neutral,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem neutral_gap (hk : scaleOK) (hs : Wide) (F : Check) :
    (𝔼 s, |score (model k hk s) F - score (neutral k hk) F|) ≤ toll := by
  let B : Scores := fun X _ ↦ Pr[= true | F X].toReal
  have hr : (Matrix.of B).rank ≤ Budget := by
    refine (NativeProtocol.factor_rank B (fun X (_ : Unit) ↦ Pr[= true | F X].toReal)
      (fun _ _ ↦ 1) (fun _ _ ↦ by simp [B])).trans ?_
    rw [Fintype.card_unit]
    unfold NativeHints.budget
    exact Nat.one_le_two_pow
  have hb (X s) : |B X s| ≤ 1 := by
    rw [show B X s = Pr[= true | F X].toReal from rfl,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have hu := control k hk B (δ := toll) (fun c x e ↦
    NativeHybrid.rank_cost k hs _ (fun T z ↦ simulate k hk c x T e z) B hr hb)
  simp only [dependent,independent_eq,B] at hu
  simpa only [score,PartialSearch.event] using hu

theorem neutral_uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, ∀ hi, ∀ (F : HelperEntropy.Observation i → ProbComp Bool),
      Mixture (HelperEntropy.signals i) F (P.eval i) →
      |score (neutral i hi) F - score ($ᵗ (HelperEntropy.Observation i)) F| ≤ δ i := by
  obtain ⟨ε,hε,h⟩ := raw_uniform hl P
  obtain ⟨δ,hδ,ht⟩ := transfer hl P
  refine ⟨_,negligible_ofReal_add NativeHints.loss_small (negligible_ofReal_add hδ hε),?_⟩
  filter_upwards [HelperEntropy.space] with i hs
  intro hi F hf
  have hb := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ ht i hi s F hf)
  refine le_trans ?_ (add_le_add (neutral_gap i hi hs F) (add_le_add hb (h i F hf)))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun s _ ↦ ?_
  rw [abs_sub_comm _ (score (neutral i hi) F),abs_sub_comm (score (raw i s) F) (score (model i hi s) F)]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
