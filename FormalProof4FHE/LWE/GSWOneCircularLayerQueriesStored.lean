import FormalProof4FHE.LWE.GSWOneCircularLayerQueriesOutput

/-! # Uniform approximation after stored Boolean circuits and adaptive queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerQueries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction

open NativeCube (Dual)

open BooleanRestriction (Short sample Tape sample_lift sample_uniform)
open SharedLayers (Simple Circuit)
open RepeatedSwitch (bundle failure cost)

/-! ## Approximating the answers on a common distribution of restrictions -/

section

variable {X : Type} {n u d m a t r L c v b : ℕ}
local notation "TapeX" => Bits n × Tape n L (d+a)
local notation "eps" => (c:ℝ) * cost u m d t r a

def Approx (v b : ℕ) (η : ℝ) {I : Type} [Fintype I] (A : I → Bits u → ℝ) :=
  ∃ J : I → Bits u → ℝ, (∀ i, Dual v (2^b) (J i)) ∧
    (𝔼 i, 𝔼 x, |A i x - J i x|) ≤ η

theorem mixture {I P : Type} [Fintype I] [Fintype P] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : (∑ i, p i) = 1) {η : ℝ}
    (A : I → P → Bits u → ℝ) (ha : ∀ i, Approx v b η (A i)) :
    Approx v b η (fun z x ↦ ∑ i, p i * A i z x) := by
  unfold Approx at *
  choose J hj he using ha
  refine ⟨fun z x ↦ ∑ i, p i * J i z x,fun z ↦ ?_,?_⟩
  · have h := ParitySystems.aggregate Finset.univ (fun i ↦ |p i| * 2^b)
      (fun i x ↦ p i * J i z x) (fun i ↦ NativeCube.dual_scale (hj i z) (p i))
    simpa only [← Finset.sum_mul,abs_of_nonneg (hp _),hq,one_mul] using h
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine le_trans (Finset.expect_le_expect fun z _ ↦
    Finset.expect_le_expect fun x _ ↦ Finset.abs_sum_le_sum_abs _ _) ?_
  simp only [Finset.expect_sum_comm,abs_mul,← Finset.mul_expect,abs_of_nonneg (hp _)]
  exact (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (he i) (hp i))).trans_eq
    (by rw [← Finset.sum_mul,hq,one_mul])

variable {W : Set (X → Bool)} {θ : Bits n → X} (hn : u ≤ n)
    (hsize : u * ((2*L+1)^(d+a) * t) ≤ n)
    (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hr : r ≤ t) (hs : Simple t W θ)

include hsize hl hw ht hr hs in
theorem fixed (f : Fin c → X → Bool) (hc : ∀ j, Circuit W m d (f j))
    {F : Bits c → ℝ} (hf : Output v b F) :
    Approx (v*r) b eps (fun (z : TapeX) x ↦ F (fun j ↦ f j (θ (sample hn z x)))) := by
  let g (z : TapeX) (j : Fin c) := (f j ∘ θ) ∘ sample hn z
  let J (z : TapeX) := if ∀ j, Short r (g z j) then F ∘ bundle (g z) else fun _ ↦ (0:ℝ)
  refine ⟨J,fun z ↦ ?_,?_⟩
  · unfold J
    split
    next h => exact hf.2 fun j ↦ RepeatedSwitch.degree (h j)
    exact NativeCube.dual_mono (NativeCube.dual_constant (by norm_num)) (one_le_pow₀ (by norm_num))
  refine le_trans (Finset.expect_le_expect fun z _ ↦ ?_)
    (RepeatedSwitch.family hn hsize hl hw ht hr hs f hc)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  change |F (bundle (g z) x) - J z x| ≤ failure r (g z)
  by_cases h : ∀ j, Short r (g z j)
  · simp [J,RepeatedSwitch.failure,h]
  · simpa only [J,RepeatedSwitch.failure,ite_eq_right h,sub_zero] using hf.1 (bundle (g z) x)

include hsize hl hw ht hr hs in
theorem average {D : X → ProbComp Bool} (hd : Reader W m d c v b D) :
    Approx (v*r) b eps (fun (z : TapeX) x ↦ Sketch.accept (D (θ (sample hn z x)))) := by
  obtain ⟨I,hI,p,f,F,hp,hq,hc,hf,he⟩ := hd
  simp_rw [he]
  exact mixture p hp hq (fun i z x ↦ F i (fun j ↦ f i j (θ (sample hn z x))))
    (fun i ↦ fixed hn hsize hl hw ht hr hs (f i) (hc i) (hf i))

end

/-! ## From circuit outputs to a stored observer approximation -/

section

variable {k h n u d m a t r L c v b : ℕ}
local notation "eps" => (c:ℝ) * cost u m d t r a
local notation "N" => dimension k
local notation "O" => StoredParity.Circuit.View k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "sig" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k

def SignalsAt (k t : ℕ) (W : Set (StoredParity.Circuit.View k → Bool)) :=
  ∀ X : HelperEntropy.Observation k, Simple t W (fun s ↦
    storeTranscript (native k) (n := dimension k) (p := publicSamples k)
      (X + stamp (native k) (publicSamples k) s))

theorem wires (ht : 2 ≤ t) : SignalsAt k t sig := by
  rintro X _ ⟨_,⟨j,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin N, NativeShift.allowed k i j := by
    cases he : NativeShift.owner k j.2.1 with
    | none => exact ⟨⟨0,by change 0 < (2 * (k+1)^5)*1; positivity⟩,Or.inl (.inl he)⟩
    | some i => exact ⟨i,Or.inl (.inr he)⟩
  exact (BooleanRestriction.unary (fun s ↦ NativeShift.entry k j (save (X + mark s))) i
    (fun s z hs ↦ NativeShift.entry_eq k X i s z hs j hi)).short.mono ht

theorem features (ht : 2 ≤ t) (B : ℕ) : SignalsAt k t (NativeShift.features k B) :=
  fun X _ hf ↦ ((NativeShift.feature_subset k B hf).2 X).short.mono ht

def Fits (k d v b n u h t r a : ℕ) :=
  FiberProbe.Budget k n u h (v*r) b ∧ 2 ≤ t ∧ r ≤ t ∧
    u * ((2*(8*t)+1)^(d+a) * t) ≤ n

theorem within {W : Set (O → Bool)} {F : offer} (hs : SignalsAt k t W)
    (hf : Reader W m d c v b F) (hr : Fits k d v b n u h t r a) :
    FiberProbe.Within F eps := by
  obtain ⟨hb,ht,hv,hsize⟩ := hr
  refine ⟨n,u,h,v*r,b,hb,?_⟩
  intro ι wi
  refine ⟨Bits n × Tape n (8*t) (d+a),inferInstance,inferInstance,
    sample hb.1,sample_uniform hb.1,sample_lift _ hb.1,fun X ↦ ?_⟩
  let θ (x : Bits n) := save (X + mark (ι x))
  have hx : Simple t W θ := fun f hg ↦ (hs X f hg).pull wi
  simp only [FiberProbe.at_view]
  exact average hb.1 hsize (by omega) le_rfl ht hv hx hf

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerQueries
