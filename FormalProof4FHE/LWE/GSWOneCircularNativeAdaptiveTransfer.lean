import FormalProof4FHE.LWE.GSWOneCircularNativeInteriorGates

/-! # Bounding acceptance by a disjoint family of observed events -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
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

open FormalProof4FHE.BlockBinary
open Mini.Remix (atRoot)
open NativeMeasure (law real_law)
open NativeHints (translated)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy uses minimum miss failure)
open Switch.Slice.Partial.Graph.Gates.Unread (loss failure_bound negligible_loss)
open NativeInterior (outside outside_fixed Avoids Available)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

/-! ## Counting disjoint events on the observed input -/

section

variable {X I : Type} [Fintype X] [Fintype I]

def answer (f : X → Bool) (b : Bool) (x : X) := decide (f x = b)
def pick (f : X → Bool) (b : Bool) (p : X → Bool) (x : X) := p x && answer f b x

noncomputable def mass (P : ProbComp X) (f : X → Bool) := score P (fun x ↦ pure (f x))

theorem sum_mass (P : ProbComp X) (f : X → Bool) (v : I → X → Bool)
    (h : ∀ x, (∑ i, accept (pure (v i x))) = accept (pure (f x))) :
    (∑ i, mass P (v i)) = mass P f := by
  simp only [mass,Fixed.expand,← h,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mass_const (P : ProbComp X) (b : Bool) : mass P (fun _ ↦ b) = accept (pure b) := by
  rw [mass,Fixed.expand,← Finset.sum_mul,Fixed.total,one_mul]

theorem complement (P : ProbComp X) (f : X → Bool) :
    mass P (answer f false) = 1 - mass P f := by
  have he (x : X) : accept (pure (answer f false x)) = 1 - accept (pure (f x)) := by
    cases h : f x <;> simp [answer,h,Sketch.accept]
  simp only [mass,Fixed.expand,he,mul_sub,mul_one,Finset.sum_sub_distrib,Fixed.total]

omit [Fintype X] in
theorem yes (P : ProbComp X) (f : X → Bool) :
    mass P (answer f true) = mass P f := by
  rw [show answer f true = f from funext fun x ↦ by simp [answer]]

def DisjointAt (p : I → X → Bool) :=
  ∀ x i j, p i x = true → p j x = true → i = j

def absent (p : I → X → Bool) (x : X) := decide (∀ i, p i x = false)

omit [Fintype X] in
theorem picked (p : I → X → Bool) (hp : DisjointAt p) (f : X → Bool) (b : Bool) (x : X) :
    (∑ i, accept (pure (pick f b (p i) x))) =
      if absent p x then 0 else accept (pure (answer f b x)) := by
  by_cases h : ∀ i, p i x = false
  · simp [pick,h,absent,Sketch.accept]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have ht := Bool.eq_true_of_not_eq_false hi
  rw [Finset.sum_eq_single i]
  · simp [pick,ht,absent,h]
  · intro j _ hj
    have he : p j x = false := Bool.eq_false_iff.mpr fun hj' ↦ hj (hp x j i hj' ht)
    simp [pick,he,Sketch.accept]
  simp

theorem limits (P : ProbComp X) (p : I → X → Bool) (hp : DisjointAt p)
    (f : X → Bool) (b : Bool) :
    (∑ i, mass P (pick f b (p i))) ≤ mass P (answer f b) ∧
    mass P (answer f b) ≤ (∑ i, mass P (pick f b (p i))) + mass P (absent p) := by
  simp only [mass,Fixed.expand]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,picked p hp,← Finset.sum_add_distrib,← mul_add]
  constructor <;> refine Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  all_goals cases absent p x <;> cases answer f b x <;> simp [Sketch.accept]

variable {Y : Type} [Fintype Y]

noncomputable def uncovered (U : ProbComp X) (p : I → Y → X → Bool) :=
  𝔼 s, mass U (absent (fun i ↦ p i s))

variable [Nonempty Y]

theorem lower (R : Y → ProbComp X) (U : ProbComp X) (p : I → Y → X → Bool)
    (hp : ∀ s, DisjointAt (fun i ↦ p i s)) (f : X → Bool) (b : Bool) {δ : ℝ}
    (h : ∀ i, (𝔼 s, (mass U (pick f b (p i s)) - mass (R s) (pick f b (p i s)))) ≤ δ) :
    mass U (answer f b) - (𝔼 s, mass (R s) (answer f b)) ≤
      Fintype.card I * δ + uncovered U p := by
  rw [← Finset.expect_const (ι := Y) Finset.univ_nonempty (mass U (answer f b)),
    ← Finset.expect_sub_distrib]
  calc
    _ ≤ 𝔼 s, ((∑ i, (mass U (pick f b (p i s)) - mass (R s) (pick f b (p i s)))) +
        mass U (absent (fun i ↦ p i s))) := by
      apply Finset.expect_le_expect
      intro s _
      rw [Finset.sum_sub_distrib,sub_add_eq_add_sub]
      exact sub_le_sub (limits U _ (hp s) f b).2 (limits (R s) _ (hp s) f b).1
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_sum_comm]
      refine add_le_add ((Finset.sum_le_sum (fun i _ ↦ h i)).trans ?_) le_rfl
      simp [nsmul_eq_mul]

theorem transfer (R : Y → ProbComp X) (U : ProbComp X) (p : I → Y → X → Bool)
    (hp : ∀ s, DisjointAt (fun i ↦ p i s)) (f : X → Bool) {δ : ℝ}
    (h : ∀ b i, (𝔼 s, |mass (R s) (pick f b (p i s)) - mass U (pick f b (p i s))|) ≤ δ) :
    |(𝔼 s, mass (R s) f) - mass U f| ≤ Fintype.card I * δ + uncovered U p := by
  have he (b : Bool) := lower R U p hp f b (δ := δ) (fun i ↦ le_trans
    (Finset.expect_le_expect fun s _ ↦ (le_abs_self _).trans (abs_sub_comm _ _).le) (h b i))
  apply abs_sub_le_iff.mpr
  constructor
  · have hb := he false
    simp only [complement,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hb
    linarith only [hb]
  simpa only [yes] using he true

end

/-! ## Testing an event selected by the exterior bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

open NativeBlock (Price Apart Consistent shortfall)

local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "tap" f:arg => (fun X : StoredParity.Circuit.View k ↦ (pure (f X) : ProbComp Bool))
local notation "stop" A:arg => (fun _ : Bits (dimension k) ↦ A)

local notation "Event" => Bits (dimension k) → StoredParity.Circuit.View k → Bool
local notation "original" =>
  (fun s : Bits (dimension k) ↦ translated k s (stamp (native k) (publicSamples k) s))

theorem conditional (Z : Move) (s : Ks) (d : offer) :
    law k Z s d = score (translated k s (Z s)) d := NativeResize.query_fresh k d _ s

theorem original_mean (f : Fn) :
    (𝔼 s, mass (original s) f) = mass realView f := by
  simp only [mass,← real_law k (tap f),conditional]

theorem deterministic (f : Fn) {b : ℕ} (hf : Builds S {f} b) : Mixture S (tap f) b := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ hf,fun _ ↦ ?_⟩
  simp

theorem pick_size (f p : Fn) {a r : ℕ} (hf : Builds S {f} a) (hp : Builds S {p} r) (b : Bool) :
    Builds S {pick f b p} (a + r + 1) :=
  combine hf hp (fun u v ↦ v && decide (u = b))

/-- At a fixed exterior assignment the circuit selecting the event may be
arbitrary. It is unchanged when the secret varies within the block. -/
def Exterior (A : Cells) (p : Event) := ∀ s t, Apart A s t → p t = p s

theorem exterior_price (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (A : Cells) (ha : D ≤ A.card) (p : Event) (he : Exterior k A p)
    (hm : ∀ s, Builds S {p s} (P.eval k)) :
    (𝔼 s, |law k (outside k (stop A)) s (tap (p s)) - mass idealView (p s)|) ≤ δ := by
  let F := fun s ↦ NativeResize.query k (tap (p s)) (outside k (stop A) s)
  have hf (s : Ks) : Mixture (HelperEntropy.signals k) (F s) ((queryPoly P).eval k) :=
    NativeResize.query_gate k _ P (deterministic k _ (hm s)) _
  have ht (s : Ks) : NativeBlock.Few k F A s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,fun v hv ↦ ?_⟩
    have hx := outside_fixed k (stop A) (fun _ _ _ ↦ rfl) s v hv
    simp only [Finset.mem_singleton,F,he s v hv,hx]
  have h := NativeBlock.priced k (fresh k) hp hδ F hf (stop A) (fun _ _ _ ↦ rfl) ht
  have hz : shortfall k D A = 0 := ite_eq_right (not_lt.mpr ha)
  simpa only [NativeBlock.loss,F,NativeResize.query_fresh,NativeResize.query_fair,hz,
    Finset.expect_const Finset.univ_nonempty,add_zero,conditional,mass] using h

/-- A single event may be realized by many different translations,
for example one per leaf of a decision tree. -/
def Preserved (A : Cells) (p : Event) (f : Fn) :=
  ∀ s b, law k mark s (tap (pick f b (p s))) =
    law k (outside k (stop A)) s (tap (pick f b (p s)))

def Fits (r : ℕ) (f : Fn) (p : Event) :=
  ∃ A : Cells, D ≤ A.card ∧ Exterior k A p ∧ (∀ s, Builds S {p s} r) ∧ Preserved k A p f

theorem event_price (P J : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly (P+J+1)).eval k) 1 δ) (hδ : 0 ≤ δ)
    (p : Event) (f : Fn) (hf : Builds S {f} (P.eval k)) (ht : Fits k (J.eval k) f p) (b : Bool) :
    (𝔼 s, |mass (original s) (pick f b (p s)) - mass idealView (pick f b (p s))|) ≤ δ := by
  obtain ⟨A,ha,he,hm,hr⟩ := ht
  have hi : Exterior k A (fun s ↦ pick f b (p s)) :=
    fun s t hv ↦ congrArg (pick f b) (he s t hv)
  have hx := exterior_price k (P+J+1) hp hδ A ha _ hi (fun s ↦ by
    rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
    exact pick_size k f (p s) hf (hm s) b)
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hx
  intro s _
  rw [← hr s b,conditional]
  rfl

end

/-! ## Adaptive events evaluated on the uniform input -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)

open NativeBlock (Price Apart Consistent shortfall)

local notation "Fn" => StoredParity.Circuit.View k → Bool

local notation "Event" => Bits (dimension k) → StoredParity.Circuit.View k → Bool
local notation "original" =>
  (fun s : Bits (dimension k) ↦ translated k s (stamp (native k) (publicSamples k) s))

variable {I : Type} [Fintype I]

theorem compare (P J : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly (P+J+1)).eval k) 1 δ) (hδ : 0 ≤ δ)
    (p : I → Event) (f : Fn) (hf : Builds S {f} (P.eval k))
    (ht : ∀ i, Fits k (J.eval k) f (p i)) (hd : ∀ s, DisjointAt (fun i ↦ p i s)) :
    |mass realView f - mass idealView f| ≤ Fintype.card I * δ + uncovered idealView p := by
  rw [← original_mean]
  exact transfer original idealView p hd f (fun b i ↦ event_price k P J hp hδ (p i) f hf (ht i) b)

def Certified (f : Fn) (m r : ℕ) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ m ∧ ∃ p : I → Event,
    (∀ i, Fits k r f (p i)) ∧ (∀ s, DisjointAt (fun i ↦ p i s)) ∧ uncovered idealView p ≤ η

theorem finite (P J : Polynomial ℕ) {δ η : ℝ} {m : ℕ}
    (hp : Price k (fresh k) D ((queryPoly (P+J+1)).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : Fn) (hf : Builds S {f} (P.eval k)) (h : Certified k f m (J.eval k) η) :
    |mass realView f - mass idealView f| ≤ m * δ + η := by
  obtain ⟨I,hI,hm,p,ht,hd,hu⟩ := h
  exact (compare k P J hp hδ p f hf ht hd).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ) hu)

theorem secure (hl : Hard dimension) (P J B : Polynomial ℕ)
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Fixed.Circuit.Gates f P)
    (h : ∀ᶠ i in atTop, Certified i (f i) (B.eval i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Fixed.Circuit.observe f i))) := by
  obtain ⟨δ,hδ,hp⟩ := NativeResize.pricing hl (queryPoly (P+J+1)) 1
  have he : negligible (fun i ↦ ENNReal.ofReal (((B.eval i : ℕ) : ℝ) * δ i)) := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      using negligible_polynomial_mul hδ B
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he hη)
    (NativeFlip.zero_to_ideal hl P _ (small_pure hf)))
  filter_upwards [h,hp] with i hi hp'
  rw [Polynomial.eval_one] at hp'
  apply ENNReal.ofReal_le_ofReal
  unfold advantage
  exact (abs_sub_le _ _ _).trans (add_le_add (finite i P J hp'.2 hp'.1 (f i) (hf i) hi)
    (abs_sub_comm _ _).le)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
