import FormalProof4FHE.LWE.GSWOneCircularChosenCorrectionConcentration

/-! # Selecting a correction adaptively from the ordinary samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (encode)

open VectorOnly (useRange)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open RepeatedTests (both accept_both joint)
open Sketch (accept)

/-! ## Compiling a choice made from the entire input table -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Tr" => NativeTriangle.Table m k
local notation "Wire" => NativeTriangle.signals m k
local notation "O" => ViewObserver k
local notation "base" D:arg => score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) D

noncomputable def budget (P B : Polynomial ℕ) :=
  B + NativeTriangle.budget (SparseFlip.budget P)

def run (D : O) (Z : Tr → Tr) (t : Tr) := SplitSeed.judge m k D (t,Z t)

theorem gates (hk : idx ≤ k) (P B : Polynomial ℕ)
    (D : O) (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k)) (Z : Tr → Tr)
    (hz : Builds Wire (pull Z Wire) (B.eval k)) :
    Mixture Wire (run m k D Z) ((budget P B).eval k) := by
  rw [budget,Polynomial.eval_add]
  have h := NativeCoupled.pair id Z (NativeCoupled.identity Wire) hz
  rw [zero_add] at h
  exact NativeCoupled.compose _ h (SplitSeed.efficient m k hk P D hd)

noncomputable def discrepancy (D : O) (Z : Tr → Tr) (t : Tr) :=
  |SplitSeed.value m k D t (Z t) - base D|

end

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "wire" i:arg => NativeTriangle.signals (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r
local notation "base" i:arg D:arg => score
  (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) D

theorem common (hl : Hard u.dim) (P B J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → L) (D : L → ViewObserver i) (Z : L → (tr i) → (tr i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Builds (wire i) (pull (Z l) (wire i)) (B.eval i)) →
          (𝔼 s, 𝔼 r, discrepancy m i (D (z s)) (Z (z s)) (low i s r)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := concentration u hl (budget P B) J
  refine ⟨ε,he,?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro L hL hj z D Z hd hz
  exact hi L hj z (fun l ↦ run m i (D l) (Z l))
    (fun l ↦ gates m i hk P B _ (hd l) _ (hz l)) (fun l ↦ base i (D l))
    (fun l ↦ range _) (fun l t ↦ SplitSeed.uniform m i hk (D l) t (Z l t))

theorem secure (hl : Hard u.dim) (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (Z : ∀ i, (tr i) → (tr i))
    (hz : ∀ᶠ i in atTop, Builds (wire i) (pull (Z i) (wire i)) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 s, 𝔼 r, discrepancy m i (D i) (Z i) (low i s r))) := by
  obtain ⟨ε,he,h⟩ := common u hl P B 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hz] with i hi hv
  exact ENNReal.ofReal_le_ofReal
    (hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ D i) (fun _ ↦ Z i) (fun _ ↦ hd i) (fun _ ↦ hv))

end

/-! ## Eliminating the first table after the choice has been made -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Tr" => NativeTriangle.Table m k
local notation "O" => ViewObserver k
local notation "coin" => Associated.Coins m k
local notation "eta" => NativeTriangle.cost m k
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k

local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "signal" s:arg => Triangle.signal (q := modulus (atRoot k))
  (width (atRoot k) - 2*scale k) s
local notation "center" D:arg s:arg v:arg => PhaseLink.center m k D s v
local notation "real" D:arg => BareTriangle.realMean k D
local notation "chg" D:arg s:arg v:arg => PhaseLink.discrepancy m k D s v
local notation "phase" s:arg t:arg => TableShift.phase s t
local notation "bnd" => narrowPrecision (atRoot k) ≤ 2^(atRoot k)

theorem actual (hk : idx ≤ k) (he : bnd) (D : O) (s : Ks) :
    |center D s (signal s) - real D| ≤ eta + (eta + rho) := by
  let Z := TableSeed.table m k 0 s 0 true
  have ho : TableSeed.Bounded m k 0 := by
    intro c
    simp [LatticeCrypto.centeredRepr]
  have hz : phase s Z = signal s := by
    simp [Z,TableShift.phase,TableSeed.table,TableSeed.entry,encode,Recycle.batch]
  have hh (r : coin) :
      |center D s (signal s) - real D| ≤ TableSeed.charge m k r.2 +
        (TableSeed.charge m k r.2 + rho) := by
    have hx := PhaseLink.normalize m k hk D r.2 s
      (Associated.fill idx _ r.1) (fun _ ↦ Associated.bounded _ _) Z
    rw [hz,abs_sub_comm] at hx
    exact (abs_sub_le _ _ _).trans (add_le_add hx
      (SplitSeed.point m k hk he D r.2 0 s _ 0 (fun _ ↦ Associated.bounded _ _) ho))
  have hv := Finset.expect_le_expect (s := Finset.univ) (fun r _ ↦ hh r)
  rw [Finset.expect_const Finset.univ_nonempty,Finset.expect_add_distrib,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hv
  have hc := PhaseLink.average_charge m k hk
  exact hv.trans (add_le_add hc (add_le_add hc le_rfl))

theorem selected (hk : idx ≤ k) (D : O) (Z : Tr → Tr) (s : Ks) (r : coin) :
    chg D s (phase s (Z (low s r))) ≤
      TableSeed.charge m k r.2 + discrepancy m k D Z (low s r) := by
  have h := PhaseLink.normalize m k hk D r.2 s
    (Associated.fill idx _ r.1) (fun _ ↦ Associated.bounded _ _) (Z (low s r))
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h le_rfl)

end

/-! ## Choosing among polynomially many circuits after all the coins are fixed -/

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "wire" i:arg => NativeTriangle.signals (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r
local notation "eta" i:arg => NativeTriangle.cost (useRange u) i

local notation "coin" i:arg => Associated.Coins (useRange u) i
local notation "baseErr" i:arg D:arg s:arg Z:arg =>
  PhaseLink.discrepancy (useRange u) i D s (TableShift.phase s Z)

theorem choice {S R L : Type} [Fintype S] [Fintype R] [Fintype L] [Nonempty L]
    {j : ℕ} {ε : ℝ} (hj : Fintype.card L ≤ j) (z : S → R → L)
    (f : L → S → R → ℝ) (hn : ∀ l s r, 0 ≤ f l s r)
    (h : ∀ l, (𝔼 s, 𝔼 r, f l s r) ≤ ε) :
    (𝔼 s, 𝔼 r, f (z s r) s r) ≤ (j:ℝ)*ε := by
  have he : 0 ≤ ε := by
    obtain ⟨l⟩ := ‹Nonempty L›
    exact (Finset.expect_nonneg (fun _ _ ↦ Finset.expect_nonneg (fun _ _ ↦ hn l _ _))).trans (h l)
  refine le_trans (b := 𝔼 s, 𝔼 r, ∑ l, f l s r)
    (Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦
      Finset.single_le_sum (f := fun l ↦ f l s r) (fun _ _ ↦ hn _ _ _) (Finset.mem_univ _)) ?_
  simp_rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum (fun l _ ↦ h l)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he

theorem menu (hl : Hard u.dim) (P B J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] [Nonempty L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → L) (D : L → ViewObserver i) (Z : L → (tr i) → (tr i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Builds (wire i) (pull (Z l) (wire i)) (B.eval i)) →
          (𝔼 s, 𝔼 r, baseErr i (D (z s r)) s (Z (z s r) (low i s r))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := common u hl P B 1
  refine ⟨fun i ↦ eta i + ((J.eval i:ℕ):ℝ)*ε i,
    negligible_ofReal_add (NativeTriangle.cost_small m) (scaled J he),?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro L hL hN hj z D Z hd hz
  let f := fun l s r ↦ discrepancy m i (D l) (Z l) (low i s r)
  have hv (l : L) : (𝔼 s, 𝔼 r, f l s r) ≤ ε i :=
    hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ D l) (fun _ ↦ Z l)
      (fun _ ↦ hd l) (fun _ ↦ hz l)
  have hl' := choice hj z f (fun _ _ _ ↦ abs_nonneg _) hv
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ selected m i hk (D (z s r))
      (Z (z s r)) s r
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add (PhaseLink.average_charge m i hk) hl')

end

end FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection
