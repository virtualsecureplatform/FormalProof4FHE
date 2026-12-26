import FormalProof4FHE.LWE.GSWOneCircularNativeRedactUniform

/-! # Security with a short interval omitted above the gadget bit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (reference address expose observeBody response body_formula)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## A view omitting an interval just above each gadget bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "delta" s:arg => shift k T (turn ι s)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

def Reads (g : ℕ) (f : ViewObserver k) :=
  ∀ (A : Mask) (u v : Body), expose k T u = expose k T v →
    NativeCarry.through k u = NativeCarry.through k v → high k g u = high k g v →
    f (save (A,u)) = f (save (A,v))

theorem response_bound (f : ViewObserver k) (A : Mask) (x y : Body) :
    |response k f A x - response k f A y| ≤ 1 := by
  have h₁ (u : Body) : response k f A u ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have h₀ (u : Body) : 0 ≤ response k f A u := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith [h₀ x,h₁ y],by linarith [h₀ y,h₁ x]⟩

theorem score_eq (f : ViewObserver k) (s : Ks) (v : Body) :
    observeBody k f s v = expectation Noise
      (fun e ↦ 𝔼 A, response k f A (binaryEmbed s ᵥ* A + v + e)) := by
  rw [body_formula,HelperEntropy.exchange]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [NativeHints.trial,PartialSearch.event]
  rfl

theorem fixed (s : Ks) (b : Body) (f : ViewObserver k) {g : ℕ} (hf : Reads k T g f) :
    |(𝔼 A, response k f A (binaryEmbed s ᵥ* A + b + delta s)) -
      𝔼 A, response k f A (binaryEmbed s ᵥ* A + b)| ≤ M*(1/2:ℝ)^g := by
  refine compare s b (delta s) (step k) (2^g) ?_ (response k f)
    (response_bound k f) ?_ (by positivity) (step_cost k ι T s g)
  · by_cases h : ∃ i, s i = true
    · exact .inl h
    exact .inr (blank k ι T s h)
  intro A x hx
  unfold response
  have hu := NativeCarry.cancel k T (turn ι s) (NativeCarry.turn_symm ι s)
  have he : expose k T (x + delta s) = expose k T x := by
    rw [NativeHints.expose_add,hu,add_zero]
  rw [hf _ _ _ he (NativeCarry.through_add k T _ x) hx.symm]

theorem average (s : Ks) (v : Body) (f : ViewObserver k) {g : ℕ} (hf : Reads k T g f) :
    |observeBody k f s (v + delta s) - observeBody k f s v| ≤ M*(1/2:ℝ)^g := by
  rw [score_eq,score_eq]
  apply NativeBias.iid_average
  intro e _
  simp only [← add_assoc,add_right_comm _ (delta s) e]
  simpa only [← add_assoc] using fixed k ι T s (v+e) f hf

end

/-! ## The fresh comparison with upper bits visible -/

section

variable (k : ℕ)
local notation "M" => count k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem estimate (f : ViewObserver k) {g : ℕ} (hf : Reads k T g f) :
    NativeCarry.gap k ι T f ≤ M*(1/2:ℝ)^g := by
  rw [NativeCarry.gap]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    (fun s _ ↦ average k ι T s (model k ι T s) f hf))

theorem secure (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (g : ℕ → ℕ) (hg : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(g i))))
    (h : ∀ᶠ i in atTop, ∃ (e : Place i) (U : Finset (Fin (dimension i))),
      (∀ p, e p ∈ U) ∧ Reads i U (g i) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := NativeCarry.negligible_distance hl P
  have hs : negligible (fun i ↦ ENNReal.ofReal (count i * (1/2:ℝ)^(g i))) := by
    simpa only [rowPolynomial_eval] using scaled rowPolynomial hg
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small hε) hs)
  filter_upwards [h,ht] with i hi hu
  obtain ⟨e,U,hU,he⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (NativeCarry.bound i e U (f i))).2,hu _ _ hU _ (hf i),
    estimate i e U _ he]

def omitted (i : ℕ) := reach (logWidth i)

theorem family (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Reads i Finset.univ (omitted i) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf omitted log_decay
  filter_upwards [h] with i hi
  exact ⟨NativeCarry.place i,Finset.univ,fun _ ↦ Finset.mem_univ _,hi⟩

end

/-! ## Restoring the full view from one missing interval per pair -/

section

variable (k : ℕ)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

open NativeHints (Edge archive baseLevel)

def window (g : ℕ) (b : Body) (e : Edge k T) : Fin (2^g) :=
  ⟨(b (reference k e.val.1.val e.val.2.val)).val / 2^(cutoff k+1) % 2^g,
    Nat.mod_lt _ (by positivity)⟩

theorem window_card (g : ℕ) :
    Fintype.card (Edge k T → Fin (2^g)) = 2^(g * T.card.choose 2) := by
  rw [Fintype.card_fun,Fintype.card_fin,NativeHints.edge_card,pow_mul]

theorem combine {x y g j : ℕ} (hl : x % 2^j = y % 2^j)
    (hm : x / 2^j % 2^g = y / 2^j % 2^g) (hh : x / 2^(j+g) = y / 2^(j+g)) : x = y := by
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hh
  have h : x / 2^j = y / 2^j := (Nat.mod_add_div _ _).symm.trans
    (by rw [hm,hh,Nat.mod_add_div])
  exact (Nat.mod_add_div _ _).symm.trans (by rw [hl,h,Nat.mod_add_div])

theorem recover {g : ℕ} {b c : Body} (hl : NativeCarry.through k b = NativeCarry.through k c)
    (hm : window k T g b = window k T g c) (hh : high k g b = high k g c) :
    archive k T b = archive k T c := by
  funext e
  let i := e.val.1.val
  let j := e.val.2.val
  let u := reference k i j
  have hm' : (b u).val / 2^(cutoff k+1) % 2^g = (c u).val / 2^(cutoff k+1) % 2^g :=
    congrArg Fin.val (congrFun hm e)
  have hl' : (b u).val % 2^(cutoff k+1) = (c u).val % 2^(cutoff k+1) :=
    congrFun (congrFun (congrFun hl (min i j)) (max i j)) (baseLevel k)
  have hh' := congrFun hh (levelRow k (min i j,(max i j).succ) (baseLevel k))
  rw [high_pair,high_pair] at hh'
  have he : b u = c u := ZMod.val_injective _ (combine hl' hm' hh')
  exact congrArg (NativeHints.top k) he

theorem complete (g : ℕ) :
    Function.Injective (fun b : Body ↦
      (expose k T b,NativeCarry.through k b,high k g b,window k T g b)) := by
  intro b c h
  obtain ⟨he,h⟩ := Prod.mk.inj h
  obtain ⟨hl,h⟩ := Prod.mk.inj h
  obtain ⟨hh,hm⟩ := Prod.mk.inj h
  exact NativeHints.exposed_injective k T (Prod.ext he (recover k T hl hm hh))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
