import FormalProof4FHE.LWE.GSWOneCircularOrientationResidualEquivalence

/-! # Bounding joint observers with two communication protocols -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

/-! ## Charging the interval width under independent inputs -/

section

open NativeBias (correlated independentMean)

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Fn" => (Fin n → G) → G → Bits n → ℝ

theorem ordered (D : G → G) {L U : Fn} (h : ∀ T z s, L T z s ≤ U T z s) :
    (𝔼 s, correlated D L s) ≤ 𝔼 s, correlated D U s ∧
    (𝔼 s, independentMean L s) ≤ 𝔼 s, independentMean U s := by
  constructor <;> refine Finset.expect_le_expect fun _ _ ↦
    Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦ h _ _ _

omit [AddCommGroup G] in
theorem independent_swap (J : Fn) :
    (𝔼 s, independentMean J s) = 𝔼 T, 𝔼 z, 𝔼 s, J T z s := by
  unfold independentMean
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _

theorem interval_bound (k : ℕ) {r : ℕ} (D : G → G) (hD : NativeCube.Representative r D)
    (L J U W : Fn) (ε : ℝ)
    (hL : ∀ z, NativeRows.Pass r k (fun T s ↦ L T z s))
    (hU : ∀ z, NativeRows.Pass r k (fun T s ↦ U T z s))
    (hl : ∀ T z s, L T z s ≤ J T z s) (hu : ∀ T z s, J T z s ≤ U T z s)
    (hw : ∀ T z, (𝔼 s, (U T z s - L T z s)) ≤ ε + 𝔼 s, W T z s) :
    |(𝔼 s, correlated D J s) - 𝔼 s, independentMean J s| ≤
      (1/2:ℝ)^k + ε + 𝔼 s, independentMean W s := by
  have h (F : Fn) (hf : ∀ z, NativeRows.Pass r k (fun T s ↦ F T z s)) :
      |(𝔼 s, correlated D F s) - 𝔼 s, independentMean F s| ≤ (1/2:ℝ)^k := by
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (ProjectionSize.compare k D hD F hf)
  have hg : (𝔼 s, independentMean U s) - (𝔼 s, independentMean L s) ≤
      ε + 𝔼 s, independentMean W s := by
    have he := Finset.expect_le_expect (s := Finset.univ)
      (fun T _ ↦ Finset.expect_le_expect (s := Finset.univ) (fun z _ ↦ hw T z))
    simp only [Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty] at he
    rw [independent_swap,independent_swap,independent_swap]
    exact he
  obtain ⟨hl₁,hl₂⟩ := ordered D hl
  obtain ⟨hu₁,hu₂⟩ := ordered D hu
  rw [abs_le]
  constructor
  · linarith only [hg,hl₁,hu₂,(abs_le.mp (h L hL)).1]
  · linarith only [hg,hu₁,hl₂,(abs_le.mp (h U hU)).2]

theorem avg_unif {X : Type} [Fintype X] [Nonempty X] (F G W : X → ℝ)
    {ε : ℝ} (h : ∀ x, |F x - G x| ≤ ε + W x) :
    |(𝔼 x, F x) - 𝔼 x, G x| ≤ ε + 𝔼 x, W x := by
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    using Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ h x)

theorem avg_law {X : Type} [Fintype X] (μ : ProbComp X) (F G W : X → ℝ)
    {ε : ℝ} (h : ∀ x, |F x - G x| ≤ ε + W x) :
    |expectation μ F - expectation μ G| ≤ ε + expectation μ W := by
  refine (NativeAux.abs_average _ _ _).trans ?_
  simpa only [expectation_add,expectation_const] using Span.mono_E μ h

theorem swap_unif {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (F G W : X → Y → ℝ)
    {ε : ℝ} (h : ∀ x, |(𝔼 y, F x y) - 𝔼 y, G x y| ≤ ε + 𝔼 y, W x y) :
    |(𝔼 y, 𝔼 x, F x y) - 𝔼 y, 𝔼 x, G x y| ≤ ε + 𝔼 y, 𝔼 x, W x y := by
  simpa only [Finset.expect_comm (Finset.univ : Finset X) (Finset.univ : Finset Y)]
    using avg_unif _ _ _ h

theorem swap_law {X Y : Type} [Fintype X] [Fintype Y] [SampleableType Y] (μ : ProbComp X)
    (F G W : X → Y → ℝ) {ε : ℝ}
    (h : ∀ x, |(𝔼 y, F x y) - 𝔼 y, G x y| ≤ ε + 𝔼 y, W x y) :
    |(𝔼 y, expectation μ (fun x ↦ F x y)) - 𝔼 y, expectation μ (fun x ↦ G x y)| ≤
      ε + 𝔼 y, expectation μ (fun x ↦ W x y) := by
  simpa only [HelperEntropy.exchange] using avg_law μ _ _ _ h

end

/-! ## Bounding a joint observer by two communication protocols -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))

local notation "smallN" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "Vq" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits smallN × (Fin R → Vq) × (Fin R → Vq)

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "A" => OrientationBudget.price d k
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k

open NativeBias (correlated independentMean)
open ProjectionSize (payoff low simulate)
open Parity (combine)
local notation "budget" => (A-2)*N
local notation "form" => (Tmat) → (im) → Ks → ℝ
local notation "test" => (Obs) → Ks → ℝ

/-- The bounds may use the shared data freely. The expected width
at each normalized key is charged to a separate observer W and slack ε. -/
def Bracket (F W : Family) (ε : ℝ) :=
  ∀ X : Obs, Clean k X → ∃ L U : test,
    NativeSparse.Random A budget L ∧ NativeSparse.Random A budget U ∧
    ∀ Y, Clean k Y → Shared k allBits Y X →
      (∀ t, L Y t ≤ NativeBias.pay k F Y t ∧ NativeBias.pay k F Y t ≤ U Y t) ∧
      (𝔼 t, (U Y t - L Y t)) ≤ ε + 𝔼 t, NativeBias.pay k W Y t

theorem xor_swap (b : Ks) (f : Ks → ℝ) :
    (𝔼 s, f (combine s b)) = 𝔼 t, f t := by
  apply Fintype.expect_equiv (Parity.flipBy b)
  intro s
  have h : combine s b = combine b s := by
    funext i
    simp [Parity.combine,Bool.xor_comm]
  rw [h]
  rfl

theorem conditional (hk : scaleOK) (hw : Wide k) (hr : room)
    (F W : Family) {ε : ℝ} (hf : Bracket k d F W ε)
    (b : Ks) (c : Low) (x : Seeds) (e : Fin M → Q) :
    let J := payoff k d hk (sample k b id F) c x e
    let Z := payoff k d hk (sample k b id W) c x e
    |(𝔼 s, correlated (low k d H) J s) - 𝔼 s, independentMean J s| ≤
      Half + ε + 𝔼 s, independentMean Z s := by
  let Y := fun (T : Tmat) (z : im) ↦ NativeWindow.prepare k b (simulate k d hk c x T e z)
  have hc (T z) : Clean k (Y T z) := NativeOrientation.select_normal k _
  have hs (T z) : Shared k allBits (Y T z) (Y 0 z) :=
    NativeWindow.prepare_shared k hw _ _ _ (ProjectionSize.shared k d hk c x T 0 e z) b
  choose L U hl hu he using fun z ↦ hf (Y 0 z) (hc _ _)
  let pull : ((im) → test) → form :=
    fun V T z s ↦ V z (Y T z) (combine s b)
  have hp (V : (im) → test) (hv : ∀ z, NativeSparse.Random A budget (V z)) (z) :
      NativeRows.Pass H k (fun T s ↦ pull V T z s) :=
    within k d hr ((hv z).pull (fun T ↦ Y T z) (fun s ↦ combine s b))
  have hp' (V : Family) (T z s) :
      payoff k d hk (sample k b id V) c x e T z s = NativeBias.pay k V (Y T z) (combine s b) := by
    simp only [payoff,NativeBias.pay,sample,NativeWindow.post_score,id_eq,Y]
  refine interval_bound k _ (ProjectionSize.representative k d H)
    (pull L) _ (pull U) _ ε (hp _ hl) (hp _ hu) ?_ ?_ ?_
  · intro T z s
    rw [hp']
    exact ((he z _ (hc _ _) (hs T z)).1 _).1
  · intro T z s
    rw [hp']
    exact ((he z _ (hc _ _) (hs T z)).1 _).2
  intro T z
  simp only [hp',pull]
  rw [xor_swap k b (fun t ↦ U z (Y T z) t - L z (Y T z) t),xor_swap k b]
  exact (he z _ (hc _ _) (hs T z)).2

theorem residual_le (hk : scaleOK) (hw : Wide k) (hr : room)
    (F W : Family) {ε : ℝ} (hf : Bracket k d F W ε) :
    residual k d F ≤ Half + ε + separate k d hk W := by
  rw [residual,dite_eq_left hk]
  refine avg_unif _ _ _ fun b ↦ swap_unif _ _ _ fun c ↦
    swap_law _ _ _ _ fun x ↦ swap_law _ _ _ _ fun e ↦ ?_
  exact conditional k d hk hw hr F W hf b c x e

end

/-! ## Uniform exceptional events suffice for the fresh key -/

section

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
open NativeDisclosure (Families Bounded)

def Rare (W : Families) : Prop :=
  negligible (fun i ↦ ENNReal.ofReal
    (score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
      (showBits i (W i) ∘ unpacked i)))

include hd hl in
theorem independent_small (Q : Polynomial ℕ) (W : Families) (hW : Bounded Q W) (hr : Rare W) :
    ∃ η : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (η i)) ∧
      ∀ᶠ i in atTop, ∀ hk, separate i d hk (W i) ≤ η i := by
  obtain ⟨ε,he,ht⟩ := ProjectionSize.transfer d hd hl (NativeOrientation.charge + Q)
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl)
    (NativeOrientation.charge + Q)
  have hc := negligible_ofReal_add he HelperEntropy.charge_small
  have hb := negligible_ofReal_add (negligible_ofReal_add hc
    DiscreteGaussianTail.half_pow_negligible) hδ
  refine ⟨_,negligible_ofReal_add hb hr,?_⟩
  filter_upwards [ht,hu,eventually_ge_atTop (2^20)] with i hi ha hh
  intro hk
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    (separate_le i d hk (hd _) (OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i)))
      (hi hk) (fun f hf ↦ ha _ hf (blank i)) _ (hW i)))

include hd hl in
/-- The width may be large on an exceptional event. Its efficient
upper estimate W only has to be rare on a uniform stored transcript. -/
theorem bracket_security (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (Q : Polynomial ℕ) (W : Families) (hW : Bounded Q W) (hR : Rare W)
    {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Bracket i d (restored i (D i)) (W i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply (test_iff d hd hl P D hD).mpr
  obtain ⟨δ,hδ,hU⟩ := independent_small d hd hl Q W hW hR
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hη) hδ)
  filter_upwards [h,hU,smaller,NativeWindow.wide,eventually_ge_atTop (2^20)] with i hi hu hk hw hh
  apply ENNReal.ofReal_le_ofReal
  exact (residual_le i d hk hw (OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i)))
    _ _ hi).trans (add_le_add le_rfl (hu hk))

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationResidual
