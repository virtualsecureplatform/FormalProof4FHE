import FormalProof4FHE.LWE.GSWOneCircularNativeSplitHintGates

/-! # Linear hints on a shared secret and the stored GSW comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## The finite comparison with an ordinary binary LWE batch -/

section

variable (k : ℕ) {d : ℕ}
local notation "N" => dimension k
local notation "L" => (dimension k+1)*count k
local notation "W" => width k
local notation "Source" => BatchTranscript (ZMod (modulus k)) d (L+L)
local notation "Wire" => batch (modulus k) d (L+L) (width k)
local notation "E" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Ord" => LearningWithErrors.distr (binary d (L+L) (medium k))

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeCoupled (uniform samples length_eq)

def Access (d : ℕ) (F : Test) :=
  ∃ (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (pick : Fin (count k) → Bool), Reads e pick F

noncomputable def overhead : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let c := w*(4*w+2)
  let a := (size+1)*samples*w*(3*c+size*(3*c+c)+c)
  a+a

theorem overhead_eval :
    overhead.eval k = cost N (count k) W + cost N (count k) W := by
  simp only [overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,size_eq,length_eq]
  rfl

theorem source (F : Source → ProbComp Bool) :
    |score Ord F - score ($ᵗ Source) F| ≤ 𝔼 s, NativeExtend.deviation k F s := by
  have h : score Ord F = 𝔼 s, score (Tangent.Twin.fixed (medium k) (L+L) s) F := by
    unfold Extrapolate.score
    rw [probOutput_congr rfl (Tangent.Joint.fixed (medium k) F),
      BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  rw [h]
  have hg := Finset.abs_expect_le (s := Finset.univ) (fun s ↦
    score (Tangent.Twin.fixed (medium k) (L+L) s) F - score ($ᵗ Source) F)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hg
  exact hg

theorem finite (Z : E) (F : Test) {b : ℕ} {δ : ℝ} (hf : Mixture (signals k) F b)
    (ha : Access k d F)
    (hb : ∀ f : Source → ProbComp Bool, Mixture Wire f (overhead.eval k+b) →
      (𝔼 s, NativeExtend.deviation k f s) ≤ δ) :
    |common k Z F - uniform Z F| ≤ δ := by
  obtain ⟨e,pick,hr⟩ := ha
  rw [common,joint e pick _ Z F hr,← fair_joint e pick Z F]
  refine NativeBias.uniform_average _ _ fun r ↦ NativeBias.uniform_average _ _ fun D ↦ ?_
  refine (source k _).trans (hb _ ?_)
  rw [overhead_eval]
  exact compiled e pick (show modulus k = 2^W by unfold modulus; rfl) Z D r F hf

end

/-! ## Security for the shared key with both exterior response vectors -/

section

variable (k : ℕ) {d : ℕ}
local notation "Test" => NativeCoupled.Test k

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeCoupled (uniform samples length_eq)

def Available (D : ℕ → ℕ) (F : ∀ i, NativeCoupled.Test i) :=
  ∀ᶠ i in atTop, Access i (D i) (F i)

/-- This holds for all public translations, with both secrets equal. -/
theorem uniform_secure (D : ℕ → ℕ) (hd : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (Z : ∀ i, NativeTranspose.Interior i) (P : Polynomial ℕ)
    (F : ∀ i, NativeCoupled.Test i) (hf : NativeLinearHint.Efficient F P)
    (ha : Available D F) :
    negligible (fun i ↦ ENNReal.ofReal |common i (Z i) (F i) - uniform (Z i) (F i)|) := by
  obtain ⟨ε,hε,h⟩ := NativeExtend.secure_at D hd hl (samples+samples) (overhead+P)
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ha] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine finite i _ _ (hf i) hi ?_
  intro f hg
  exact h i _ (by rw [Polynomial.eval_add,length_eq]) f
    (by rw [Polynomial.eval_add]; exact hg)

theorem access_reroll (a : Fin (publicSamples k)) (F : Test)
    (ha : Access k d F) : Access k d (reroll k a F) := by
  obtain ⟨e,pick,h⟩ := ha
  refine ⟨e,pick,?_⟩
  intro X Y X' Y' hx hy
  rw [NativeLinearHint.reroll_mean,NativeLinearHint.reroll_mean]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  unfold NativeLinearHint.raiseAt
  exact h _ _ _ _ ⟨hx.1,fun j hj ↦ congrArg (· + _) (hx.2 j hj)⟩ hy

theorem challenge (D : ℕ → ℕ) (hd : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (a : NativePublic.Index) (P : Polynomial ℕ)
    (F : ∀ i, NativeCoupled.Test i) (hf : NativeLinearHint.Efficient F P)
    (ha : Available D F) :
    negligible (fun i ↦ ENNReal.ofReal (advantageAt i true (a i) (F i))) := by
  let G := fun i ↦ reroll i (a i) (F i)
  have hg : NativeLinearHint.Efficient G P :=
    fun i ↦ NativeLinearHint.reroll_gates i _ (hf i)
  have hb : Available D G := ha.mono fun i hi ↦ access_reroll i _ _ hi
  have ht := uniform_secure D hd hl offset P F hf ha
  have hu := uniform_secure D hd hl offset P G hg hb
  refine negligible_of_le ?_ (negligible_ofReal_add ht hu)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [advantageAt,NativeLinearHint.random_score,NativeLinearHint.genuine_score,
    ite_true,G,NativeLinearHint.uniform_reroll]
  rw [abs_sub_comm (common i (offset i) (reroll i (a i) (F i)))]
  exact abs_sub_le _ _ _

end

/-! ## The paired uniform reference gives the original ideal stored distribution -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "takeNoise" => ProbComp.sampleIID (count k) (fresh k)

open NativeCoupled (flat uniform unwrap layout unfoldMask)
open NativeLinearHint (coeffs test)
open StoredParity.Circuit (Circular)
local notation "ref" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

theorem translated (B : Mask) (w : Long) (z : Body) (F : Obs → ℝ) :
    (𝔼 A : Mask, 𝔼 v : (Body), F (A + (unwrap w).1 - B - coeffs k none,v + z)) =
      𝔼 X, F X := by
  rw [NativePad.avg_prod]
  refine Fintype.expect_equiv (Equiv.addRight ((unwrap w).1 - B - coeffs k none))
    _ _ fun A ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addRight,add_sub_assoc]

theorem uniform_left (w : Long) (z : Body) (F : Obs → ℝ) :
    (𝔼 A : Mask, 𝔼 v : (Long),
      F (A + (unwrap w).1 - (unwrap v).1 - coeffs k none,(unwrap v).2 + z)) =
      𝔼 X, F X := by
  have hx (G : Obs → ℝ) : (𝔼 v : (Long), G (unwrap v)) = 𝔼 X, G X :=
    Fintype.expect_equiv flat.symm _ _ fun _ ↦ rfl
  have ha (A : Mask) := hx (fun X ↦ F (A + (unwrap w).1 - X.1 - coeffs k none,X.2 + z))
  simp only [ha]
  simp only [NativePad.avg_prod]
  rw [Finset.expect_comm]
  have h (B : Mask) := translated k B w z F
  simp only [NativePad.avg_prod] at h
  simp only [h,Finset.expect_const Finset.univ_nonempty]

theorem uniform_store (Z : Box) (d : offer) :
    uniform Z (test k d) = score ref d := by
  rw [NativePublic.ideal_eq]
  let F : Obs → ℝ := fun X ↦ accept (d (save X))
  have he : score ($ᵗ Obs) (liftObserver g N pub d) = 𝔼 X, F X := by
    simp only [Extrapolate.score,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rfl
  rw [he]
  simp only [uniform,test,NativeLinearHint.combine,NativeCoupled.expose,Sketch.accept,PartialSearch.event,
    Finset.expect_const Finset.univ_nonempty,← HelperEntropy.exchange takeNoise]
  rw [← expectation_const takeNoise (𝔼 X, F X)]
  refine congrArg (expectation takeNoise) (funext fun z ↦ ?_)
  symm
  trans 𝔼 w : (Long), 𝔼 A : Mask, 𝔼 v : (Long),
    F (A + (unwrap w).1 - (unwrap v).1 - coeffs k none,(unwrap v).2 + z)
  · simp only [uniform_left,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  rw [Finset.expect_comm]
  rfl

end

/-! ## From paired linear samples to the original stored game -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

open NativeCoupled (flat uniform unwrap layout unfoldMask)
open NativeLinearHint (coeffs test)
open StoredParity.Circuit (Circular)
local notation "ref" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "raw" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)

noncomputable def gap (d : offer) : ℝ :=
  |common k (offset k) (test k d) - uniform (offset k) (test k d)|

theorem comparison (hk : 4 ≤ k) (d : offer) :
    |gap k d - abs (score raw d - score ref d)| ≤ NativeLinearHint.rate k := by
  rw [gap,uniform_store]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact NativeLinearHint.compare_real k hk d

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (hg : negligible (fun i ↦ ENNReal.ofReal (gap i (d i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add NativeLinearHint.rate_small hg) (NativeFlip.zero_to_ideal hl P d hd))
  filter_upwards [eventually_ge_atTop 4] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (zero _ _ _ _) _)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  have h := comparison i hi (d i)
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

/-- Equivalence for the converted observers. The statement on the right
does not impose a restriction on the response coordinates they can read. -/
theorem circular_iff (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (d i))) := by
  constructor
  · intro h P d hd
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeLinearHint.rate_small
      (NativeFlip.real_to_ideal hl h P d hd))
    filter_upwards [eventually_ge_atTop 4] with i hi
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add.mp (abs_le.mp (comparison i hi (d i))).2)
  exact fun h P d hd ↦ original hl P d hd (h P d hd)

/-- A sufficient condition on the converted observer. -/
theorem converted (D : ℕ → ℕ) (hd : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (h : Small d P)
    (ha : Available D (fun i ↦ test i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  original (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl)
    P d h (uniform_secure D hd hl offset _ _ (NativeLinearHint.efficient P d h) ha)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint
