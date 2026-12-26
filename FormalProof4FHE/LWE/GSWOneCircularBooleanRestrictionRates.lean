import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionSample

/-! # Security when the response to complementation has bounded depth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction StoredParity.Circuit.Correction.Worst.Padding
open GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot grows index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeSlice (freeCount)

def depthBound : ℕ → ℕ → ℕ
  | 0, k => atRoot k
  | d+1, k => depthBound d (atRoot k)

theorem depth_lower (d k : ℕ) : 2 ≤ depthBound d k := by
  induction d generalizing k with
  | zero => rw [depthBound,atRoot]; omega
  | succ d ih => exact ih _

theorem depth_negligible (d : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^depthBound d k)) := by
  induction d with
  | zero => exact index_negligible DiscreteGaussianTail.half_pow_negligible
  | succ d ih => exact index_negligible ih

theorem depth_space (d c : ℕ) :
    ∀ᶠ i in atTop, c * (depthBound d i)^(d+1) ≤ i+1 := by
  induction d generalizing c with
  | zero =>
    filter_upwards [grows.eventually (eventually_ge_atTop (36*c))] with i hi
    rw [depthBound,pow_one]
    apply le_of_mul_le_mul_left _ (show 0 < (36:ℕ) by decide)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hi).trans ((show atRoot i * atRoot i ≤ (atRoot i+1)^2
      by nlinarith).trans (HelperEntropy.root_upper i))
  | succ d ih =>
    filter_upwards [grows.eventually (ih c),grows.eventually (ih 36)] with i hc hh
    let t := depthBound d (atRoot i)
    have ht : 1 ≤ t := (by decide : 1 ≤ (2:ℕ)).trans (depth_lower _ _)
    apply le_of_mul_le_mul_left _ (show 0 < (36:ℕ) by decide)
    rw [depthBound]
    calc
      _ ≤ 36 * (c * t^((d+1)+(d+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega)))
      _ = (c*t^(d+1)) * (36*t^(d+1)) := by rw [pow_add]; ring
      _ ≤ (atRoot i+1)^2 := by rw [sq]; exact Nat.mul_le_mul hc hh
      _ ≤ _ := HelperEntropy.root_upper i

theorem fits (d : ℕ) :
    ∀ᶠ i in atTop, freeCount i 1 * ((2*(8*depthBound d i)+1)^d * depthBound d i)
      ≤ dimension i := by
  let C := 4^(1+1:ℕ) * (NativeCube.constantFactor+1)
  filter_upwards [depth_space d (C * 17^d)] with i hi
  let t := depthBound d i
  have h : 2*(8*t)+1 ≤ 17*t := by have : 2 ≤ t := depth_lower _ _; omega
  calc
    _ ≤ (C * (i+1)^4) * ((17*t)^d * t) := Nat.mul_le_mul
      (NativeSlice.free_upper i 1) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h d))
    _ = (C * 17^d * t^(d+1)) * (i+1)^4 := by ring
    _ ≤ (i+1) * (i+1)^4 := Nat.mul_le_mul_right _ hi
    _ = (i+1)^5 := by ring
    _ ≤ dimension i := by rw [dim_formula]; exact Nat.le_mul_of_pos_left _ (by decide)

theorem depth_budget (d : ℕ) :
    ∀ᶠ i in atTop, depthBound d i ≤ (i+1)^4 := by
  filter_upwards [depth_space d 1] with i hi
  rw [one_mul] at hi
  exact (Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans (hi.trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _))

noncomputable def fee (d m k : ℕ) :=
  ((m:ℝ)+1)^d * (1/2:ℝ)^depthBound d k +
    freeCount k 1 * (1/2:ℝ)^depthBound d k

theorem fee_negligible (d : ℕ) (P : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (fee d (P.eval i) i)) := by
  apply negligible_ofReal_add
  · simpa using scaled ((P+1)^d) (depth_negligible d)
  · let B : Polynomial ℕ := 2 * (Polynomial.X+1)^5
    refine negligible_of_eventuallyLE ?_ (scaled B (depth_negligible d))
    filter_upwards [NativeSlice.vanishing_fraction 1 1] with i hi
    rw [one_mul,dim_formula] at hi
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    simpa [B] using hi

end

/-! ## Averaging restricted decision trees over arbitrary observer coins -/

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
variable {m d a : ℕ}
local notation "small" => (1/2:ℝ)^t
variable {u b : ℕ}
open NativeSlice (Systematic Uniform)
open NativeCube (PullsBack)
open Parity (combine flipBy)
local notation "Draw" => Bits n × Tape n L d
open NativeCube (Dual Tree Degree)

def bitValue (x : Bool) : ℝ := if x then 1 else 0

theorem value_abs (x : Bool) : |bitValue x| ≤ 1 := by cases x <;> norm_num [bitValue]

def Average (m d : ℕ) (A : Bits n → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Bits n → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Formula m d (f i)) ∧
    ∀ s, A s = ∑ i, p i * bitValue (f i s)

theorem short_tree {f : Fn} (hf : Short t f) : Tree 1 t (bitValue ∘ f) := by
  induction hf with
  | leaf t b => exact .leaf _ _ (value_abs b)
  | branch i _ _ ih jh =>
    have hd : Degree 1 (fun x : Bits n ↦ x i) := by
      simpa using Degree.mul i (Degree.constant 0 true)
    convert Tree.query hd ih jh using 1
    funext x
    simp only [Function.comp_apply]
    split <;> rfl

theorem mix_dual {I : Type} [Fintype I] (p : I → ℝ) (g : I → Bits n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) {B : ℝ} (hg : ∀ i, Dual 1 B (g i)) :
    Dual 1 B (fun x ↦ ∑ i, p i * g i x) := by
  intro f a ha hh
  simp only [Finset.mul_sum,mul_left_comm (f _) (p _),Finset.expect_sum_comm,← Finset.mul_expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * (B*a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hg i f a ha hh) (hp i)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

noncomputable def clamp (t : ℕ) (f : Fn) (σ : Bits u → Bits n) (a : ℝ) (s : Bits n) :=
  if Short t (f ∘ σ) then bitValue (f s) else a

theorem clamp_dual {a : ℝ} (ha : |a| ≤ 1) (ht : t ≤ b) (f : Fn) (σ : Bits u → Bits n) :
    Dual 1 (2^b) (clamp t f σ a ∘ σ) := by
  change Dual 1 (2^b) (fun x ↦ clamp t f σ a (σ x))
  by_cases h : Short t (f ∘ σ)
  · simp only [clamp,h,ite_true]
    exact NativeCube.tree_dual (short_tree (h.mono ht))
  · simp only [clamp,h,ite_false]
    exact NativeSlice.constant ha

theorem clamp_gap (t : ℕ) (f : Fn) (σ : Bits u → Bits n) (s : Bits n) :
    clamp t f σ 1 s - clamp t f σ 0 s = miss t (f ∘ σ) := by
  unfold clamp miss
  split <;> simp

theorem clamp_between (t : ℕ) (f : Fn) (σ : Bits u → Bits n) (s : Bits n) :
    clamp t f σ 0 s ≤ bitValue (f s) ∧ bitValue (f s) ≤ clamp t f σ 1 s := by
  unfold clamp
  split
  · exact ⟨le_rfl,le_rfl⟩
  · cases f s <;> norm_num [bitValue]

theorem bracket {A : Bits n → ℝ} (hA : Average m d A)
    (hn : u ≤ n) (hr : u * ((2*L+1)^d * t) ≤ n)
    (hl : 0 < L) (hw : 8 * t ≤ L) (ht : 2 ≤ t) (hb : t ≤ b) :
    ∃ F : ℝ → (Draw) → Bits n → ℝ,
      (∀ a, |a| ≤ 1 → ∀ p, Dual 1 (2^b) (F a p ∘ sample hn p)) ∧
      (∀ p s, F 0 p s ≤ A s ∧ A s ≤ F 1 p s) ∧
      ∀ w : (Draw) → Bits n,
        (𝔼 p, (F 1 p (w p) - F 0 p (w p))) ≤ ((m:ℝ)+1)^d * small + u * small := by
  obtain ⟨I,hI,q,f,hq,hs,hf,he⟩ := hA
  refine ⟨fun a p s ↦ ∑ i, q i * clamp t (f i) (sample hn p) a s,?_,?_,?_⟩
  · intro a ha p
    exact mix_dual q (fun i ↦ clamp t (f i) (sample hn p) a ∘ sample hn p) hq hs
      (fun _ ↦ clamp_dual ha hb _ _)
  · intro p s
    rw [he]
    exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (clamp_between _ _ _ _).1 (hq i),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (clamp_between _ _ _ _).2 (hq i)⟩
  · intro w
    simp only [← Finset.sum_sub_distrib,← mul_sub,clamp_gap,Finset.expect_sum_comm,
      ← Finset.mul_expect]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ mul_le_mul_of_nonneg_left
      (sample_short hn hr hl hw ht (hf i)) (hq i))).trans ?_
    rw [← Finset.sum_mul,hs,one_mul]

end

/-! ## Fixed-depth responses in the original one-circular experiment -/

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction StoredParity.Circuit.Correction.Worst.Padding
open GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot grows index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeSlice (freeCount)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (orbitBits pattern)
open NativeProtocol (undo)
variable (k : ℕ) {m d : ℕ}
local notation "N" => dimension k
local notation "im" => HelperEntropy.Image k
local notation "EType" => Finset (Fin (dimension k)) → ViewObserver k
local notation "u" => freeCount k 1
local notation "t" => depthBound d k
local notation "copies" => 8*(depthBound d k)

def Bounded (d m : ℕ) (E : EType) := ∀ X, Average m d (orbitBits k E X)

theorem restriction (hr : u * ((2*copies+1)^d * t) ≤ N) (hn : u ≤ N)
    (hb : t ≤ (k+1)^4) (hf : NativeCube.FitsDegree k 1)
    {E : EType} (h : Bounded k d m E) :
    NativeSlice.Restricted k E (fee d m k) := by
  have ht := depth_lower d k
  have hl : 0 < copies := by omega
  let σ := sample (L := copies) (d := d) hn
  refine ⟨u,1,(k+1)^4,_,inferInstance,inferInstance,σ,sample_lift im hn,sample_uniform hn,
    NativeSlice.free_room k 1,NativeCube.fits_offset k 1 hf,?_⟩
  choose F hd ha hg using fun X ↦ bracket (h X) hn hr hl le_rfl ht hb
  refine ⟨fun p X ↦ F X 0 p,fun p X ↦ F X 1 p,
    fun p X ↦ hd X 0 (by norm_num) p,fun p X ↦ hd X 1 (by norm_num) p,
    fun p X x ↦ ha X p _,?_⟩
  intro X
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ hg X (fun p ↦ σ p x)

theorem bounded_eventually (d : ℕ) (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ E, Bounded i d (P.eval i) E →
      NativeSlice.Restricted i E (fee d (P.eval i) i) := by
  filter_upwards [fits d,NativeSlice.vanishing_fraction 1 1,depth_budget d,
    NativeCube.fixed_degree 1] with i h1 h2 h3 h4
  rw [one_mul] at h2
  exact fun _ h ↦ restriction i h1 h2 h3 h4 h

theorem bounded_original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (d : ℕ) (B : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Bounded i d (B.eval i) (undo i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply NativeSlice.original_secure hl P D hd (fun i ↦ fee d (B.eval i) i) (fee_negligible d B)
  filter_upwards [h,bounded_eventually d B] with i hi hr
  exact hr _ hi

theorem bounded_disclosure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, NativeProtocol.Efficient i (E i) (P.eval i)) (d : ℕ) (B : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Bounded i d (B.eval i) (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.disclosed i (E i))) := by
  apply NativeSlice.disclosure_secure hl P E he (fun i ↦ fee d (B.eval i) i) (fee_negligible d B)
  filter_upwards [h,bounded_eventually d B] with i hi hr
  exact hr _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
