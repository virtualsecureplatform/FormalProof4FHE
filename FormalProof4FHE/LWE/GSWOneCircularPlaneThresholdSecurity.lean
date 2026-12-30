import FormalProof4FHE.LWE.GSWOneCircularPlaneSampleSecurity

/-! # Statistical security against adaptive threshold comparisons -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlaneThreshold
open Matrix Filter Finset
open scoped FormalProof4FHE ENNReal Topology
open Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open DigitSlice (Observers)
open BitPlane (Varies)
open IntervalCover (noise)
open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index levelRow)
open GSWQuadraticPreimageGSW
open WalshShatter (Fits Count)
open PlaneSample (Controls Allowed)
open PrecisionBudget (span)
open WalshSample (patterns)

/-! ## Converting the shattering bound to a negligible error -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "L" => (span k+1)

def height (b d : ℕ) := (N-b)/(d+2) - 10*L

theorem key_log : Nat.log 2 N + 4 ≤ 10*L := by
  have hd : N = 2*K^5 := Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq k
  have hk : K < 2^L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hn : N < 2^(L*5+1) := by
    rw [hd,pow_succ' 2 (L*5),pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hk (by decide)) (by decide)
  have hp := Nat.log_lt_of_lt_pow (show N ≠ 0 by rw [hd]; positivity) hn
  omega

theorem fits {b d : ℕ} (h : b+10*L*(d+2) ≤ N) : Fits N (height k b d) b d := by
  have hh : 10*L ≤ (N-b)/(d+2) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hu : (height k b d + 10*L)*(d+2) ≤ N-b := by
    rw [height,Nat.sub_add_cancel hh]
    exact Nat.div_mul_le_self _ _
  have he := Nat.mul_le_mul_right d (key_log k)
  unfold Fits
  linarith only [hu,he,show N-b+b=N from Nat.sub_add_cancel (by omega),show 0 ≤ span k by omega]

end

def Slow (b d : ℕ → ℕ) :=
  ∀ c : ℕ, ∀ᶠ k in atTop, b k+c*(span k+1)*(d k+2) ≤ dimension k

theorem long {b d : ℕ → ℕ} (h : Slow b d) (c : ℕ) :
    ∀ᶠ k in atTop, c*(span k+1) ≤ height k (b k) (d k) := by
  filter_upwards [h (c+10)] with k hk
  have he : (c+10)*(span k+1) ≤ (dimension k-b k)/(d k+2) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [add_mul] at he
  unfold height
  omega

theorem decay {b d : ℕ → ℕ} (h : Slow b d) :
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^(height k (b k) (d k)))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro c
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [long h (c+1),eventually_ge_atTop 1] with k hk hp
  have hu : k^c * k ≤ 2^height k (b k) (d k) := by
    rw [← pow_succ]
    have hl : k ≤ 2^(span k+1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
    refine (Nat.pow_le_pow_left hl _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hk
  change (k:ℝ)^c * (1/2:ℝ)^height k (b k) (d k) ≤ (k:ℝ)⁻¹
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact_mod_cast hu

/-! ## A label followed by adaptive comparisons on all masks -/

section
variable {I X Z : Type}

inductive Program (I X : Type) : {Y : Type} → (I → X → Y) → ℕ → ℕ → Prop
  | start {Y : Type} [Fintype Y] (g : I → Y) {b : ℕ} (h : Fintype.card Y ≤ 2^b) :
      Program I X (fun i _ ↦ g i) b 0
  | enlarge {Y : Type} {F : I → X → Y} {b d c e : ℕ} (prev : Program I X F b d)
      (hb : b ≤ c) (hd : d ≤ e) : Program I X F c e
  | compute {Y Z : Type} {F : I → X → Y} {b d : ℕ} (prev : Program I X F b d)
      (G : X → Y → Z) : Program I X (fun i x ↦ G x (F i x)) b d
  | query {Y : Type} {F : I → X → Y} {b d e : ℕ} (prev : Program I X F b d)
      (G : I → X × Y → Bool) (hg : WalshShatter.Dimension G e) :
      Program I X (fun i x ↦ (F i x,G i (x,F i x))) b (d+e)

theorem threshold {Y : Type} {F : I → X → Y} {b d e : ℕ} (prev : Program I X F b d)
    (a : I → Fin e → ℝ) (v : X → Y → Fin e → ℝ) :
    Program I X (fun i x ↦ (F i x,decide (0 ≤ a i ⬝ᵥ v x (F i x)))) b (d+e) := by
  exact prev.query (fun i z ↦ decide (0 ≤ a i ⬝ᵥ v z.1 z.2))
    (WalshShatter.threshold ⟨a,fun z ↦ v z.1 z.2,by simp⟩)

theorem counted [Fintype I] {F : I → X → Z} {b d : ℕ} (hp : Program I X F b d) :
    Count F b d := by
  induction hp with
  | start g h => exact WalshShatter.label g h
  | enlarge _ hb hd ih =>
    intro A a ha
    exact (ih A a ha).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add hb (Nat.mul_le_mul_left _ hd)))
  | compute _ G ih => exact WalshShatter.local_map ih G
  | query _ _ hg ih => exact WalshShatter.ask ih hg

theorem restrict [Fintype I] {Y : Type} {F : I → X → Z} {b d : ℕ} (hf : Count F b d)
    (E : Y → X) : Count (fun i y ↦ F i (E y)) b d := by
  intro A a ha
  let B := A.image E
  let e : A → B := fun y ↦ ⟨E y,mem_image_of_mem E y.property⟩
  refine le_trans (b := ((patterns F B).image (fun z ↦ z ∘ e)).card) ?_
    (card_image_le.trans (hf _ _ (card_image_le.trans ha)))
  apply card_le_card
  intro z hz
  obtain ⟨i,rfl⟩ := WalshShatter.member hz
  exact mem_image.mpr ⟨fun x ↦ F i x,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩

end

/-! ## Threshold programs for each active position or the complete mask -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "L" => (span k+1)

def Local (b d : ℕ) (D : offer) :=
  ∀ (i : Index k) (r : Level) (l : ℕ), r.val ≤ l → l < W →
    ∀ A : Masks, Varies k (levelRow k i r) l A →
      Count (fun y x ↦ out k D (A x,y)) b d

def FullMask (b d : ℕ) (D : offer) :=
  Program Y Mask (fun y A ↦ out k D (A,y)) b d

theorem global_to_local {b d : ℕ} {D : ViewObserver k} (hg : FullMask k b d D) :
    Local k b d D :=
  fun _ _ _ _ _ A _ ↦ restrict (counted hg) A

theorem controls {b d : ℕ} (hs : b+10*L*(d+2) ≤ N) {D : ViewObserver k}
    (hd : Local k b d D) : Controls k (height k b d) D := by
  intro i r l hr hl
  exact PlaneSample.simple k D _ _ (fits k hs) (hd i r l hr hl)

def labels := K^5

def terms := K^5/L^2

theorem room (c : ℕ) (hc : 2*c ≤ L) (hk : 2 ≤ k) : labels k+c*L*(terms k+2) ≤ N := by
  have hn : N = 2*K^5 := Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq k
  have hb : span k ≤ K := Nat.log_le_self _ _
  have hl : 2*L^2 ≤ K^5 := by
    have ha := Nat.pow_le_pow_left (show L ≤ 2*K by omega) 2
    have hd : 8 ≤ K^3 := (by norm_num : 8 ≤ 3^3).trans (Nat.pow_le_pow_left (by omega) _)
    have hu := Nat.mul_le_mul_right (K^2) hd
    nlinarith only [ha,hu]
  have hm : terms k * L^2 ≤ K^5 := Nat.div_mul_le_self _ _
  have hh := Nat.mul_le_mul_right (L*(terms k+2)) hc
  unfold labels
  linarith only [hn,hl,hm,hh]

end

theorem slow : Slow labels terms := by
  intro c
  filter_upwards [IntervalBits.log_grows.eventually (eventually_ge_atTop (2*c)),
    eventually_ge_atTop 2] with k hc hk
  have hh : Nat.log 2 k ≤ span k := Nat.log_mono_right (Nat.le_succ k)
  exact room k c (by omega) hk

theorem allowed {b d : ℕ → ℕ} (hs : Slow b d) {D : Observers}
    (hd : ∀ᶠ k in atTop, Local k (b k) (d k) (D k)) : Allowed D := by
  refine ⟨_,decay hs,?_⟩
  filter_upwards [hs 10,hd] with k hk hh using controls k hk hh

theorem family {b d : ℕ → ℕ} (hs : Slow b d) {D : Observers}
    (hd : ∀ᶠ k in atTop, FullMask k (b k) (d k) (D k)) (χ : DigitSlice.Noises) :
    DigitSlice.Secure χ D := by
  apply PlaneSample.secure χ D (allowed hs ?_)
  filter_upwards [hd] with k hk using global_to_local k hk

theorem explicit {D : Observers}
    (hd : ∀ᶠ k in atTop, FullMask k (labels k) (terms k) (D k)) :
    Operational.Reusable noise ∧ Operational.Reusable fresh ∧
      DigitSlice.Secure noise D ∧ DigitSlice.Secure fresh D :=
  ⟨Operational.interval_correct,Operational.native_correct,family slow hd _,family slow hd _⟩

end FormalProof4FHE.LWE.GSWOneCircular.PlaneThreshold
