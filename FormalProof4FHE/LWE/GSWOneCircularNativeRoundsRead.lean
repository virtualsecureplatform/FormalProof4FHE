import FormalProof4FHE.LWE.GSWOneCircularNativeRoundsInternal

/-! # Adaptive scans that disclose all columns incident to each selected block -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Blocks" => Finset (Fin (dimension k))

/-- Only the path followed by the fixed observations is charged.
At each stage the next block may depend on all earlier columns. -/
def Scan : ℕ → ℕ → Blocks → ViewObserver k → Prop
  | 0, spent, T, d => ∃ b, reserve k + spent + b ≤ T.card ∧ Described k T d b
  | r+1, spent, T, d => ∃ D ⊆ T, ∀ y,
      Scan r (spent + bits k) (T \ D) (rest k (openBlock k D) d y)

def left (spent : ℕ) (T : Blocks) := T.card - (reserve k + spent)

theorem scan_size {r spent : ℕ} {T : Blocks} {d : ViewObserver k}
    (h : Scan k r spent T d) : reserve k + spent + r * bits k ≤ T.card := by
  induction r generalizing spent T d with
  | zero =>
    rw [Scan] at h
    obtain ⟨b,hb,_⟩ := h
    omega
  | succ r ih =>
    rw [Scan] at h
    obtain ⟨D,_,h⟩ := h
    have ht := (ih (h (save 0))).trans (Finset.card_le_card Finset.sdiff_subset)
    rw [Nat.succ_mul]
    omega

theorem scan_spend (spent : ℕ) (T D : Blocks) (hd : D ⊆ T)
    (h : reserve k + (spent + bits k) ≤ (T \ D).card) :
    charge k (openBlock k D) * 2^bits k * 2^left k (spent + bits k) (T \ D) =
      2^left k spent T := by
  rw [open_price,← pow_add,← pow_add]
  apply congrArg (fun i : ℕ ↦ 2^i)
  unfold left
  rw [Finset.card_sdiff_of_subset hd] at h ⊢
  have := Finset.card_le_card hd
  omega

theorem scan_rounds {r spent : ℕ} {T : Blocks} {d : ViewObserver k}
    (h : Scan k r spent T d) (ht : T = Finset.univ ∨ Restricted k T d) :
    Rounds k r (2^left k spent T) d := by
  induction r generalizing spent T d with
  | zero =>
    rw [Scan] at h
    obtain ⟨b,hb,hd⟩ := h
    rw [Rounds]
    rcases ht with rfl|ht
    · apply described_leaf
      · refine ⟨Finset.univ,b,?_,hd⟩
        simp only [Finset.card_univ,Fintype.card_fin] at hb ⊢
        unfold left reserve remaining at *
        simp only [Finset.card_univ,Fintype.card_fin]
        omega
      simp only [Finset.card_univ,Fintype.card_fin] at hb
      unfold left remaining reserve at *
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨L,inst,hc,hL⟩ := last_block k T d ht hd
    exact ⟨L,inst,hc.trans (Nat.pow_le_pow_right (by decide) (by unfold left; omega)),hL⟩
  | succ r ih =>
    rw [Scan] at h
    obtain ⟨D,hD,h⟩ := h
    have hz := scan_size k (h (save 0))
    rw [Rounds]
    refine ⟨openBlock k D,2^left k (spent + bits k) (T \ D),by positivity,
      (scan_spend k spent T D hD (by omega)).le,open_valid k D d,?_⟩
    intro y
    apply ih (h y)
    right
    rcases ht with rfl|ht
    · rw [show Finset.univ \ D = Dᶜ by ext i; simp]
      exact first_block k D d y
    exact next_block k T D d ht y

theorem scan_admissible {r : ℕ} {d : ViewObserver k}
    (h : Scan k r 0 Finset.univ d) : Admissible k d := by
  refine ⟨_,_,?_,scan_rounds k h (Or.inl rfl)⟩
  have hs := scan_size k h
  simp only [left,Finset.card_univ,Fintype.card_fin,← pow_succ',NativeHints.budget] at hs ⊢
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve remaining at *
  omega

theorem scan_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ r, Scan i r 0 Finset.univ (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply rounds_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨r,hr⟩ := hi
  exact scan_admissible i hr

/-! ## Unrestricted block choices followed by linear observations -/

/-- At the last stage an observer may use the transformed key and
either dense linear measurements or all eligible weighted row sums.
The weights and even the number of measurements may depend on the run. -/
def FinalReads (T : Blocks) (d : ViewObserver k) (p : ℕ) :=
  (∃ K : Measurements k p, Reads k T K d) ∨
    ∃ U : Fin p → Fin N → R, ReadsFamily k T U d

def Reading : ℕ → ℕ → Blocks → ViewObserver k → Prop
  | 0, spent, T, d => ∃ p, reserve k + spent + highCount k * p ≤ T.card ∧ FinalReads k T d p
  | r+1, spent, T, d => ∃ D ⊆ T, ∀ y,
      Reading r (spent + bits k) (T \ D) (combined k (keep k Dᶜ) d y)

theorem reading_scan {r spent : ℕ} {T : Blocks} {d : ViewObserver k}
    (h : Reading k r spent T d) : Scan k r spent T d := by
  induction r generalizing T spent d with
  | zero =>
    rw [Reading] at h
    obtain ⟨p,hp,hd⟩ := h
    rw [Scan]
    refine ⟨_,hp,?_⟩
    rcases hd with ⟨K,hK⟩|⟨U,hU⟩
    · exact measured k T d K hK
    exact family_description k T U d hU
  | succ r ih =>
    rw [Reading] at h
    obtain ⟨D,hD,h⟩ := h
    rw [Scan]
    exact ⟨D,hD,fun y ↦ ih (h y)⟩

theorem reading_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ r, Reading i r 0 Finset.univ (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply scan_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨r,hr⟩ := hi
  exact ⟨r,reading_scan i hr⟩

theorem grows : ∀ᶠ i in atTop, reserve i + i * bits i + highCount i * i ≤ (i+1)^5 := by
  filter_upwards [eventually_ge_atTop ((3*36^4 + 2)^2)] with i hi0
  have hi : 1 ≤ i := by omega
  rw [high_count i hi]
  have hb : bits i = 2*(atRoot i+1)^7 := by
    unfold NativeAux.bits width scale
    rw [dim_formula]
    ring
  have hx := HelperEntropy.root_upper i
  have hh : (atRoot i+1)^7 * (atRoot i+1) ≤ (36*(i+1))^4 := by
    rw [← pow_succ,show 7+1 = 2*4 by rfl,pow_mul]
    exact Nat.pow_le_pow_left hx _
  have hs : reserve i = bits i + i + 1 := rfl
  rw [hs,hb]
  suffices 2 * (atRoot i+1)^7 + 2*i+1 ≤ (i+1)^4 by
    rw [show (i+1)^5 = (i+1)^4*(i+1) by ring]
    nlinarith [Nat.mul_le_mul_right (i+1) this]
  have ht : 3*36^4+2 ≤ atRoot i + 1 := by
    have hq : 3*36^4+2 ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi0
    unfold atRoot
    omega
  have h2 : 2*i+1 ≤ (atRoot i+1)^7 := by
    have h0 : 2*i+1 ≤ (atRoot i+1)^2 := by
      have hq : i < (Nat.sqrt i + 1)^2 := by simpa only [pow_two] using Nat.lt_succ_sqrt i
      unfold atRoot
      nlinarith
    exact h0.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hx' := (Nat.mul_le_mul_left _ ht).trans hh
  rw [mul_pow] at hx'
  omega

/-- At most k blocks may be chosen in succession, leaving half or
more of the indices on every path. -/
def HalfScan : ℕ → Blocks → ViewObserver k → Prop
  | 0,T,d => (k+1)^5 ≤ T.card ∧ ∃ p ≤ k, FinalReads k T d p
  | r+1,T,d => ∃ D ⊆ T, ∀ y, HalfScan r (T \ D) (combined k (keep k Dᶜ) d y)

theorem half_reading {r spent : ℕ} {T : Blocks} {d : ViewObserver k}
    (hk : reserve k + k * bits k + highCount k * k ≤ (k+1)^5)
    (h : HalfScan k r T d) (hs : spent + r * bits k ≤ k * bits k) :
    Reading k r spent T d := by
  induction r generalizing spent T d with
  | zero =>
    rw [HalfScan] at h
    obtain ⟨ht,p,hp,hd⟩ := h
    rw [Reading]
    refine ⟨p,?_,hd⟩
    have := Nat.mul_le_mul_left (highCount k) hp
    omega
  | succ r ih =>
    rw [HalfScan] at h
    obtain ⟨D,hD,h⟩ := h
    rw [Reading]
    refine ⟨D,hD,fun y ↦ ih (h y) ?_⟩
    rw [Nat.succ_mul] at hs
    omega

theorem half_scan_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ r ≤ i, HalfScan i r Finset.univ (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply reading_secure hl P d hd
  filter_upwards [grows,h] with i hg hi
  obtain ⟨r,hr,ha⟩ := hi
  exact ⟨r,half_reading i hg ha (by rw [zero_add]; exact Nat.mul_le_mul_right _ hr)⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
