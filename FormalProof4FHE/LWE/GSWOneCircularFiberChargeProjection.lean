import FormalProof4FHE.LWE.GSWOneCircularGrowingQueriesSecurity

/-! # Charging the mean error of approximation inside overlap classes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberCharge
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
open FiberProbe (compose error_at bounded)
open CubeProbe (gate)

/-! ## Averaging an observation-dependent error across all overlap classes -/

section

variable {N n h r d : ℕ} {B : Type}
local notation "keys" => Bits N
local notation "free" => Bits n

open FiberSwitch (Fits colors defect Full cube)

theorem bound (G : Type) [AddCommGroup G] {t : ℕ} {δ : ℝ}
    (hs : Fits N d n h t) (hδ : 0 ≤ δ) (C : Fin d → keys)
    (F : (Fin d → Fin (N+1)) → keys → ℂ)
    (H : (Fin d → Fin (N+1)) → keys → ℝ)
    (hf : ∀ i s, ‖F i s‖ ≤ 1) (hn : ∀ i s, 0 ≤ H i s)
    (hb : ∀ i (ι : free → keys), Wiring ι → PullsBack G ι →
      ‖𝔼 x, F i (ι x)‖ ≤ (𝔼 x, H i (ι x)) + δ) :
    ‖𝔼 s, F (BinaryAux.code C s) s‖ ≤
      (𝔼 s, H (BinaryAux.code C s) s) + (δ + n * (1/2:ℝ)^t) := by
  let e : Fin n × Fin h ⊕ Fin (N-n*h) ≃ Fin N :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      exact Nat.add_sub_of_le hs.1)
  rw [FiberSwitch.average e (colors e C),FiberSwitch.uniform e (colors e C)]
  simp only [FiberSwitch.fixed]
  refine (PhasePacking.norm_average _).trans ?_
  calc
    _ ≤ 𝔼 s, ((𝔼 x, H (BinaryAux.code C s) (cube e (colors e C) s x)) +
        (δ + defect e (colors e C) s)) := by
      apply Finset.expect_le_expect
      intro s _
      unfold defect
      split
      next hfull =>
        rw [add_zero]
        exact hb _ _ (FiberSwitch.wiring e _ s) (FiberSwitch.lift G hfull)
      refine le_add_of_nonneg_of_le (Finset.expect_nonneg fun _ _ ↦ hn _ _) ?_
      exact (PhasePacking.norm_average _).trans
        (Finset.expect_le Finset.univ_nonempty fun _ _ ↦
          (hf _ _).trans (le_add_of_nonneg_left hδ))
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty]
      exact add_le_add le_rfl (add_le_add le_rfl (FiberSwitch.rare e C hs))

end

/-! ## Mean errors after an observation-dependent charge -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I] [Nonempty I]
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "Ks" => Bits (dimension k)
local notation "out" => Bits u
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)

/-- The charge B can depend on the whole unshifted observation and the
candidate key. Only its mean on each restricted cube is used here. -/
def Close (D : Ks → offer) (B : Ks → Obs → ℝ) (n u r b : ℕ) (η : ℝ) :=
  ∀ ι : Bits n → Ks, Wiring ι →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : I → Bits u → Bits n),
      NativeSlice.Uniform σ ∧ (∀ i, PullsBack (Fin (2^(r+1+1))) (σ i)) ∧
      ∀ Y, ∃ J : I → Bits u → ℝ, (∀ i, Dual r (2^b) (J i)) ∧
        (𝔼 i, 𝔼 x, |test k (D (ι (σ i x))) Y - J i x|) ≤ (𝔼 x, B (ι x) Y) + η

variable {D : Bits (dimension k) → ViewObserver k}
    {B : Bits (dimension k) → HelperEntropy.Observation k → ℝ}
    {ι : Bits n → Bits (dimension k)}
    (hι : PullsBack (Fin (2^(r+1+1))) ι)
    (W : Bits (dimension k) → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (hω : Root (r+1) ω)

include hι hw hω in
theorem restricted (hd : Close D B n u r b η) (wi : Wiring ι)
    (hr : Room u (r+1) (r+1+1) b t) (Y : (Rot) → Obs) :
    ‖𝔼 x, read k (r+1) ω (ι x) (fun T ↦ W (ι x) * test k (D (ι x)) (Y T))‖ ≤
      (𝔼 x, 𝔼 T, B (ι x) (Y T)) + (η + δ) := by
  obtain ⟨I,_,_,σ,hσ,hp,ha⟩ := hd ι wi
  choose J hj he using ha
  let g (i : I) (x : out) := ι (σ i x)
  let F (i : I) (x : out) := read k (r+1) ω (g i x)
    (fun T ↦ W (g i x) * test k (D (g i x)) (Y T))
  let H (i : I) (x : out) := read k (r+1) ω (g i x) (fun T ↦ W (g i x) * J (Y T) i x)
  rw [FiberProbe.uniform hσ,← add_assoc]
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
        conv_rhs => lhs; rw [Finset.expect_comm]
        simpa only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] using
          Finset.expect_le_expect (s := Finset.univ) (fun T _ ↦ he (Y T))
  refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  exact CubeProbe.weighted (compose hι (hp i)) (fun x ↦ W (g i x)) (fun _ ↦ hw _)
    hω (fun T ↦ hj (Y T) i) hr

end

/-! ## A probe comparison averaged over projected observations -/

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

def Paid (B : Ks → Obs → ℝ) (τ : ℝ) :=
  (∀ s X, 0 ≤ B s X) ∧ ∀ z : Obs,
    (𝔼 s, expectation draw fun Y ↦ B s (Y s + z)) ≤ τ

variable {D : Bits (dimension k) → ViewObserver k}
    {B : Bits (dimension k) → HelperEntropy.Observation k → ℝ} {τ : ℝ}
    (hd : Close D B n u r b η) (hn : 0 ≤ η) (hp : Paid B τ)
    (hs : FiberSwitch.Fits (dimension k) (FreeSet.aux k) n h t)
    (hr : Room u (r+1) (r+1+1) b t)

include hd hn hp hs hr in
theorem projected (hω : Root (r+1) ω) (A : Ks → Bool) (Z : (Rot) → Obs) :
    ‖𝔼 s, read k (r+1) ω s (fun T ↦ predicted k draw (gate D A s) s (Z T))‖ ≤
      τ + (η + δ + extra) := by
  let f := fun (s : Ks) (T : Rot) (Y : Ks → Obs) ↦ test k (gate D A s) (Y s + Z T)
  let g := fun (s : Ks) (T : Rot) (Y : Ks → Obs) ↦ B s (Y s + Z T)
  refine (DiscGroups.weighted draw f g (fun s T ↦ wave k (r+1) ω s T)
    (c := 1) (d := η + δ + extra) ?_).trans ?_
  swap
  · rw [one_mul]
    exact add_le_add (Finset.expect_le Finset.univ_nonempty fun T _ ↦ hp.2 (Z T)) le_rfl
  intro Y hy
  obtain ⟨C,v,hv⟩ := OuterLWE.factors k µ _ _ Y hy
  rw [one_mul,Finset.expect_comm (f := fun T s ↦ g s T Y)]
  simp only [f,g,hv]
  let F (i : img) (s : Ks) := read k (r+1) ω s (fun T ↦ test k (gate D A s) (v i + Z T))
  let H (i : img) (s : Ks) := 𝔼 T, B s (v i + Z T)
  refine bound Q hs (by positivity : 0 ≤ η + δ) C F H
    (fun i s ↦ bounded hω s (fun T ↦ v i + Z T) _)
    (fun i s ↦ Finset.expect_nonneg fun _ _ ↦ hp.1 _ _) ?_
  intro i ι wi hι
  let W : Ks → ℝ := fun s ↦ if A s then 1 else 0
  have hw (s) : |W s| ≤ 1 := by unfold W; split <;> norm_num
  have he (s : Ks) (X : Obs) : test k (gate D A s) X = W s * test k (D s) X := by
    cases ha : A s <;> simp [gate,ha,W,PairBalance.test,ShiftBounds.below]
  simp only [F,he]
  exact restricted hι W hw hω hd wi hr (fun T ↦ v i + Z T)

variable (ht : 0 ≤ τ)

include hd hn hp hs hr ht in
theorem compare (he : 0 ≤ ε) (A : Ks → Bool)
    (hc : ∀ s, Simulates k (gate D A s) ε) (z : Obs) :
    |𝔼 s, (value k µ (gate D A s) s z - score fair (gate D A s))| ≤
      2^(r+1) * FourProbe.cost k (ε + (τ + (η + δ + extra))) := by
  refine DyadicProbe.compare k (r+1) id (gate D A) ?_ (add_nonneg he (by positivity)) z
  intro j ℓ y ω hw v
  let Z := fun x ↦ y + DyadicProbe.add k (r+1) j ℓ x v
  let view₀ := fun s ↦ read k (r+1) ω s (fun x ↦ value k µ (gate D A s) s (Z x))
  let H := fun s ↦ read k (r+1) ω s (fun x ↦ predicted k draw (gate D A s) s (Z x))
  have hh := projected hd hn hp hs hr hw A Z
  have hb : ‖(𝔼 s, view₀ s) - 𝔼 s, H s‖ ≤ ε := by
    rw [← Finset.expect_sub_distrib]
    refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
    exact DyadicProbe.continuity k (r+1) ω hw _ _ _ fun x ↦ hc s _ _
  exact (norm_le_norm_sub_add (𝔼 s, view₀ s) (𝔼 s, H s)).trans (add_le_add hb hh)

include hd hn hp hs hr ht in
theorem absolute {c : ℕ} (he : 0 ≤ ε)
    (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (hc : ∀ s, Mixture wire (D s) c) (z : Obs) :
    (𝔼 s, |value k µ (D s) s z - score fair (D s)|) ≤
      2 * (2^(r+1) * FourProbe.cost k (ε + (τ + (η + δ + extra)))) := by
  let G := fun (s : Ks) (F : offer) ↦ value k µ F s z - score fair F
  let A := fun s ↦ decide (0 ≤ G s (D s))
  let A' := fun s ↦ !(A s)
  have split_gate (s) : |G s (D s)| = G s (gate D A s) - G s (gate D A' s) := by
    exact CubeProbe.absolute_split (G s) (D s) (ShiftBounds.below k false) (CubeProbe.blank s z)
  have hb (p : Ks → Bool) : |𝔼 s, G s (gate D p s)| ≤
      2^(r+1) * FourProbe.cost k (ε + (τ + (η + δ + extra))) :=
    compare hd hn hp hs hr ht he p (fun s ↦ hu _ (CubeProbe.mix hc p s)) z
  change (𝔼 s, |G s (D s)|) ≤ _
  simp_rw [split_gate]
  rw [Finset.expect_sub_distrib,two_mul,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (hb A)) ((neg_le_abs _).trans (hb A'))

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberCharge
