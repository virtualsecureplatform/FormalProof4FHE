import FormalProof4FHE.LWE.GSWOneCircularNativeWordFamily

/-! # Adaptive systems of binary polynomial equations on the stored inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

section

open NativeCube (Degree Dual Tree raise_degree gate_bound dual_blend dual_mono dual_add
  dual_constant dual_scale)
open BooleanRestriction (Literal Wiring)

variable {n m r b : ℕ}
local notation "Response" => Bits n → ℝ
local notation "Pred" => Bits n → Bool

theorem times_literal {p f : Pred} (h : Literal p) (hf : Degree r f) :
    Degree (r+1) (fun x ↦ p x && f x) := by
  cases h with
  | const b =>
    cases b
    · simp only [Bool.false_and]
      exact .constant _ _
    simpa only [Bool.true_and] using raise_degree hf
  | bit i a =>
    have ha : (fun x : Bits n ↦ a (x i) && f x) =
        fun x ↦ ((a false && f x) ^^ (x i && ((a false ^^ a true) && f x))) := by
      funext x
      cases x i <;> cases a false <;> cases a true <;> cases f x <;> rfl
    have hc (v : Bool) : Degree r (fun x ↦ v && f x) := by
      cases v
      · simp only [Bool.false_and]
        exact .constant _ _
      simpa only [Bool.true_and] using hf
    rw [ha]
    exact .add (raise_degree (hc _)) (.mul i (hc _))

theorem substitute {p : Bits m → Bool} (h : Degree r p) {θ : Bits n → Bits m} (hθ : Wiring θ) :
    Degree r (p ∘ θ) := by
  induction h with
  | constant => exact .constant _ _
  | add _ _ ih ig => exact .add ih ig
  | mul i _ ih => exact times_literal (hθ i) ih

/-- Each test is a conjunction of arbitrarily many degree-r equations. -/
inductive Equations {n : ℕ} (r : ℕ) : (Bits n → Bool) → Prop
  | single {p : Bits n → Bool} (hp : Degree r p) : Equations r p
  | pair {p q : Bits n → Bool} (hp : Equations r p) (hq : Equations r q) :
      Equations r (fun x ↦ p x && q x)

theorem restrict_system {p : Bits m → Bool} (hp : Equations r p)
    {θ : Bits n → Bits m} (hθ : Wiring θ) : Equations r (p ∘ θ) := by
  induction hp with
  | single h => exact .single (substitute h hθ)
  | pair _ _ ih ig => exact .pair ih ig

theorem pass {p : Pred} (hp : Equations r p) {B : ℝ} {F : Response}
    (h : Dual r B F) : Dual r B (fun x ↦ if p x then F x else 0) := by
  induction hp generalizing F with
  | single hp => exact gate_bound h hp true
  | @pair p q _ _ ih ig =>
    convert ih (ig h) using 1
    funext x
    by_cases hp : p x = true <;> simp [hp]

theorem choose_branch {p : Pred} (hp : Equations r p) {B : ℝ} {F G : Response}
    (hf : Dual r B F) (hg : Dual r B G) :
    Dual r (3*B) (fun x ↦ if p x then F x else G x) := by
  have he : (fun x ↦ if p x then F x else G x) =
      fun x ↦ G x + (if p x then F x + (-1)*G x else 0) := by
    funext x
    cases p x <;> simp
  rw [he]
  exact dual_mono (dual_add hg (pass hp (dual_add hf (dual_scale hg (-1))))) (by
    norm_num
    linarith)

/-- A randomized decision tree with a unit cost for each system. -/
inductive Systems {n : ℕ} (r : ℕ) : ℕ → (Bits n → ℝ) → Prop
  | leaf (b : ℕ) (a : ℝ) (ha : |a| ≤ 1) : Systems r b (fun _ ↦ a)
  | query {b : ℕ} {p : Bits n → Bool} (hp : Equations r p) {f g : Bits n → ℝ}
      (hf : Systems r b f) (hg : Systems r b g) :
      Systems r (b+1) (fun x ↦ if p x then f x else g x)
  | random {b : ℕ} {I : Type} [Fintype I] (μ : ProbComp I)
      (f : I → Bits n → ℝ) (hf : ∀ i, Systems r b (f i)) :
      Systems r b (fun x ↦ expectation μ (fun i ↦ f i x))

theorem systems_bound {F : Bits m → ℝ} (h : Systems r b F)
    {θ : Bits n → Bits m} (hθ : Wiring θ) : Dual r (2^(2*b)) (F ∘ θ) := by
  induction h with
  | leaf _ _ ha => exact dual_mono (dual_constant ha) (one_le_pow₀ (by norm_num))
  | @query b p hp f g _ _ ih ig =>
    apply dual_mono (choose_branch (restrict_system hp hθ) ih ig)
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  | random μ f _ ih => exact dual_blend μ (J := fun i ↦ f i ∘ θ) ih

end

/-! ## Stored words as inputs to the system tests -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)

open NativeCube (Dual Room Representative Tree tree_dual)
open NativeParity (Slice Control selectRow conditional advantage_le control_of_offset)
open HelperEntropy (displacement)

local notation "view" => StoredParity.Circuit.View k
open BooleanRestriction (Literal Wiring unary)

/-- No restriction on the responses or on the other columns.
At column j each feature may inspect one entire mask word. -/
def Feature (j : Col) (f : view → Bool) :=
  ∃ i : Fin N, ∀ X Y : Obs, X.2 = Y.2 →
    (∀ a c, (c = j → a = i) → X.1 a c = Y.1 a c) → f (save X) = f (save Y)

theorem wire (j : Col) (f : view → Bool) (hf : f ∈ S) : Feature k j f := by
  obtain ⟨_,⟨⟨z,c,b⟩,rfl⟩,rfl⟩ := hf
  cases z with
  | none =>
    refine ⟨⟨0,by rw [dim_formula]; positivity⟩,fun X Y h _ ↦ ?_⟩
    simp only [Function.comp_apply,readView_storeTranscript,bit,h]
  | some r =>
    refine ⟨r,fun X Y _ h ↦ ?_⟩
    simp only [Function.comp_apply,readView_storeTranscript,bit,h r c (fun _ ↦ rfl)]

theorem literal {u : ℕ} {e : Fin u ↪ Fin (dimension k)} {j : Fin (count k)}
    {X : Bits u → HelperEntropy.Observation k} (h : Slice j e X)
    (f : view → Bool) (hf : Feature k j f) :
    Literal (fun x ↦ f (save (X x))) := by
  obtain ⟨i,hi⟩ := hf
  by_cases hr : ∃ l, e l = i
  · obtain ⟨l,rfl⟩ := hr
    apply unary _ l
    intro x y he
    refine hi _ _ (h.1 x y) (fun a c ha ↦ h.2 a c x y ?_)
    intro z hz hc
    rwa [e.injective (hz.trans (ha hc.symm))]
  have he (x y : Bits u) : f (save (X x)) = f (save (X y)) := by
    refine hi _ _ (h.1 x y) (fun a c ha ↦ h.2 a c x y ?_)
    intro z hz hc
    exact (hr ⟨z,hz.trans (ha hc.symm)⟩).elim
  rw [show (fun x ↦ f (save (X x))) = fun _ : Bits u ↦ f (save (X (fun _ ↦ false))) from
    funext fun x ↦ he x _]
  exact .const _

/-- At each column a separate system tree can realize the observer.
The features and the tree can be chosen anew for each column. -/
def Tests (r b : ℕ) (D : offer) :=
  ∀ j, Control k j → ∃ (l : ℕ) (θ : view → Bits l) (J : Bits l → ℝ),
    (∀ i, Feature k j (fun Y ↦ θ Y i)) ∧ Systems r b J ∧
    ∀ Y, Sketch.accept (D Y) = J (θ Y)

theorem admits_tests (r b : ℕ) (D : offer) (ht : Tests k r b D) :
    Admits k r (2*b) (fun _ ↦ D) := by
  intro s hs j hj
  obtain ⟨e,he⟩ := select s hs
  obtain ⟨l,θ,J,hθ,hJ,h⟩ := ht j hj
  refine ⟨e,he,fun X hx ↦ ?_⟩
  have hw : Wiring (fun x ↦ θ (save (X x))) := fun i ↦ literal k hx _ (hθ i)
  change Dual r _ (fun x ↦ Sketch.accept (D (save (X x))))
  simp_rw [h]
  exact systems_bound hJ hw

theorem systems_original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∃ r b, Fits i r ∧ 2*b ≤ allowance i r ∧ Tests i r b (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ ?_)
  filter_upwards [hd] with i hi
  obtain ⟨r,b,hr,hb,h⟩ := hi
  exact ⟨r,2*b,hr,hb,admits_tests i r b _ h⟩

theorem stored (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∃ (r b l : ℕ) (θ : StoredParity.Circuit.View i → Bits l)
      (J : Bits l → ℝ), Fits i r ∧ 2*b ≤ allowance i r ∧
      (∀ j, (fun Y ↦ θ Y j) ∈ StoredParity.Circuit.wires i) ∧ Systems r b J ∧
      ∀ Y, Sketch.accept (D i Y) = J (θ Y)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply systems_original D
  filter_upwards [hd] with i hi
  obtain ⟨r,b,l,θ,J,hr,hb,hθ,hJ,h⟩ := hi
  exact ⟨r,b,hr,hb,fun j _ ↦ ⟨l,θ,J,fun a ↦ wire i j _ (hθ a),hJ,h⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWord
