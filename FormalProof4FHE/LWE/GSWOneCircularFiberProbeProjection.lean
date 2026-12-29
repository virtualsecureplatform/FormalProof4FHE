import FormalProof4FHE.LWE.GSWOneCircularFiberSwitchCounts

/-! # Dyadic probes with approximation inside each class of fixed overlaps -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PairBalance (test)
open OuterLWE (value)
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open Extrapolate (score)

open NativeCube (PullsBack Dual Room)
open DyadicProbe (Root wave read)

open BooleanRestriction (Wiring)
open OuterLWE (predicted)
open LabeledProjection (Simulates)

/-! ## Dual approximation with error averaged over restricted keys -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I]
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "Ks" => Bits (dimension k)
local notation "free" => Bits n
local notation "out" => Bits u
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)

theorem compose {G : Type} [AddCommGroup G] {ι : free → Ks} {θ : out → free}
    (hι : PullsBack G ι) (hθ : PullsBack G θ) : PullsBack G (fun x ↦ ι (θ x)) := by
  intro T
  obtain ⟨U,c,he⟩ := hθ T
  obtain ⟨V,d,hf⟩ := hι U
  exact ⟨V,c+d,fun x ↦ by rw [hf,he,add_assoc]⟩

theorem uniform {σ : I → out → free} (hu : NativeSlice.Uniform σ) (F : free → ℂ) :
    (𝔼 x, F x) = 𝔼 i, 𝔼 y, F (σ i y) := by
  apply Complex.ext
  · simp only [Complex.re_expect]
    exact hu _
  simp only [Complex.im_expect]
  exact hu _

/-- For each restricted cube, one distribution of further restrictions
works for all observations. The approximant can depend on the observation. -/
def Close (D : Ks → offer) (n u r b : ℕ) (η : ℝ) :=
  ∀ ι : Bits n → Ks, Wiring ι →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : I → Bits u → Bits n),
      NativeSlice.Uniform σ ∧ (∀ i, PullsBack (Fin (2^(r+1+1))) (σ i)) ∧
      ∀ Y, ∃ J : I → Bits u → ℝ, (∀ i, Dual r (2^b) (J i)) ∧
        (𝔼 i, 𝔼 x, |test k (D (ι (σ i x))) Y - J i x|) ≤ η

variable {D : Bits (dimension k) → ViewObserver k}
    {ι : Bits n → Bits (dimension k)}
    (hι : PullsBack (Fin (2^(r+1+1))) ι)
    (W : Bits (dimension k) → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (hω : Root (r+1) ω)

include hw hω in
theorem error_at (s : Ks) (a b : (Rot) → ℝ) :
    ‖read k (r+1) ω s (fun T ↦ W s * a T) - read k (r+1) ω s (fun T ↦ W s * b T)‖ ≤
      𝔼 T, |a T - b T| := by
  rw [DyadicProbe.read,DyadicProbe.read,← Finset.expect_sub_distrib]
  refine (PhasePacking.norm_average _).trans (Finset.expect_le_expect ?_)
  intro T _
  rw [← mul_sub,← Complex.ofReal_sub,← mul_sub,norm_mul,DyadicProbe.norm_wave _ _ _ hω,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _)

include hι hw hω in
theorem restricted (hd : Close D n u r b η) (wi : Wiring ι)
    (hr : Room u (r+1) (r+1+1) b t) (Y : (Rot) → Obs) :
    ‖𝔼 x, read k (r+1) ω (ι x) (fun T ↦ W (ι x) * test k (D (ι x)) (Y T))‖ ≤ η + δ := by
  obtain ⟨I,_,_,σ,hσ,hp,ha⟩ := hd ι wi
  choose J hj he using ha
  let g (i : I) (x : out) := ι (σ i x)
  let F (i : I) (x : out) := read k (r+1) ω (g i x)
    (fun T ↦ W (g i x) * test k (D (g i x)) (Y T))
  let H (i : I) (x : out) := read k (r+1) ω (g i x) (fun T ↦ W (g i x) * J (Y T) i x)
  rw [uniform hσ]
  refine (norm_le_norm_sub_add (𝔼 i, 𝔼 x, F i x) (𝔼 i, 𝔼 x, H i x)).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    simp_rw [← Finset.expect_sub_distrib]
    refine (PhasePacking.norm_average _).trans ?_
    calc
      _ ≤ 𝔼 i, 𝔼 x, 𝔼 T, |test k (D (g i x)) (Y T) - J (Y T) i x| := by
        apply Finset.expect_le_expect
        intro i _
        exact (PhasePacking.norm_average _).trans (Finset.expect_le_expect fun x _ ↦
          error_at W hw hω _ (fun T ↦ test k (D (g i x)) (Y T)) (fun T ↦ J (Y T) i x))
      _ ≤ _ := by
        conv_lhs => arg 2; ext; rw [Finset.expect_comm]
        rw [Finset.expect_comm]
        exact Finset.expect_le Finset.univ_nonempty fun T _ ↦ he _
  refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  exact CubeProbe.weighted (compose hι (hp i)) (fun x ↦ W (g i x)) (fun _ ↦ hw _)
    hω (fun T ↦ hj (Y T) i) hr

end

/-! ## Using the same approximation price at every overlap vector -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I] [Nonempty I]
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "Q" => Fin (2^(r+1+1))
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (FreeSet.aux k)
local notation "img" => BinaryAux.Image k (FreeSet.aux k)
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)
local notation "extra" => ((n:ℝ)*(1/2:ℝ)^t)
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable {D : Bits (dimension k) → ViewObserver k}
    (hd : Close D n u r b η) (hn : 0 ≤ η)
    (hs : FiberSwitch.Fits (dimension k) (FreeSet.aux k) n h t)
    (hr : Room u (r+1) (r+1+1) b t)

open CubeProbe (gate)

theorem bounded (hω : Root (r+1) ω) (s : Ks) (Y : (Rot) → Obs) (D : offer) :
    ‖read k (r+1) ω s (fun T ↦ test k D (Y T))‖ ≤ 1 := by
  refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
  obtain ⟨h,g⟩ := AdaptiveOmission.unit k D (Y T)
  rw [norm_mul,DyadicProbe.norm_wave _ _ _ hω,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg h]
  exact g

include hd hn hs hr in
theorem projected (hω : Root (r+1) ω) (A : Ks → Bool) (Z : (Rot) → Obs) :
    ‖𝔼 s, read k (r+1) ω s (fun T ↦ predicted k draw (gate D A s) s (Z T))‖ ≤
      (η + δ) + extra := by
  let f := fun (s : Ks) (T : Rot) (Y : Ks → Obs) ↦ test k (gate D A s) (Y s + Z T)
  refine (DiscGroups.weighted draw f (fun _ _ _ ↦ 0) (fun s T ↦ wave k (r+1) ω s T)
    (c := 0) (d := η + δ + extra) ?_).trans_eq (by simp)
  intro Y hy
  obtain ⟨C,v,hv⟩ := OuterLWE.factors k µ _ _ Y hy
  rw [zero_mul,zero_add]
  simp only [f,hv]
  let F (i : img) (s : Ks) := read k (r+1) ω s (fun T ↦ test k (gate D A s) (v i + Z T))
  refine FiberSwitch.bound Q hs (by positivity : 0 ≤ η + δ) C F
    (fun i s ↦ bounded hω s (fun T ↦ v i + Z T) _) ?_
  intro i ι wi hι
  let W : Ks → ℝ := fun s ↦ if A s then 1 else 0
  have hw (s) : |W s| ≤ 1 := by unfold W; split <;> norm_num
  have he (s : Ks) (X : Obs) : test k (gate D A s) X = W s * test k (D s) X := by
    cases ha : A s <;> simp [gate,ha,W,PairBalance.test,ShiftBounds.below]
  simp only [F,he]
  exact restricted hι W hw hω hd wi hr (fun T ↦ v i + Z T)

include hd hn hs hr in
theorem compare (he : 0 ≤ ε) (A : Ks → Bool)
    (hc : ∀ s, Simulates k (gate D A s) ε) (z : Obs) :
    |𝔼 s, (value k µ (gate D A s) s z - score fair (gate D A s))| ≤
      2^(r+1) * FourProbe.cost k (ε + (η + δ + extra)) := by
  refine DyadicProbe.compare k (r+1) id (gate D A) ?_ (add_nonneg he (by positivity)) z
  intro j ℓ y ω hw v
  let Z := fun x ↦ y + DyadicProbe.add k (r+1) j ℓ x v
  let view₀ := fun s ↦ read k (r+1) ω s (fun x ↦ value k µ (gate D A s) s (Z x))
  let H := fun s ↦ read k (r+1) ω s (fun x ↦ predicted k draw (gate D A s) s (Z x))
  have hh := projected hd hn hs hr hw A Z
  have hb : ‖(𝔼 s, view₀ s) - 𝔼 s, H s‖ ≤ ε := by
    rw [← Finset.expect_sub_distrib]
    refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
    exact DyadicProbe.continuity k (r+1) ω hw _ _ _ fun x ↦ hc s _ _
  exact (norm_le_norm_sub_add (𝔼 s, view₀ s) (𝔼 s, H s)).trans (add_le_add hb hh)

include hd hn hs hr in
theorem absolute {c : ℕ} (he : 0 ≤ ε)
    (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (hc : ∀ s, Mixture wire (D s) c) (z : Obs) :
    (𝔼 s, |value k µ (D s) s z - score fair (D s)|) ≤
      2 * (2^(r+1) * FourProbe.cost k (ε + (η + δ + extra))) := by
  let G := fun (s : Ks) (F : offer) ↦ value k µ F s z - score fair F
  let A := fun s ↦ decide (0 ≤ G s (D s))
  let B := fun s ↦ !(A s)
  have ht (s) : |G s (D s)| = G s (gate D A s) - G s (gate D B s) := by
    exact CubeProbe.absolute_split (G s) (D s) (ShiftBounds.below k false) (CubeProbe.blank s z)
  have hb (p : Ks → Bool) : |𝔼 s, G s (gate D p s)| ≤
      2^(r+1) * FourProbe.cost k (ε + (η + δ + extra)) :=
    compare hd hn hs hr he p (fun s ↦ hu _ (CubeProbe.mix hc p s)) z
  change (𝔼 s, |G s (D s)|) ≤ _
  simp_rw [ht]
  rw [Finset.expect_sub_distrib,two_mul,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (hb A)) ((neg_le_abs _).trans (hb B))

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberProbe
