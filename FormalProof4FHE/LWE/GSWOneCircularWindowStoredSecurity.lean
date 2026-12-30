import FormalProof4FHE.LWE.GSWOneCircularWindowGapParameters
import FormalProof4FHE.LWE.GSWOneCircularPolynomialStoredSecurity

/-! # The stored GSW comparison up to nearly square root degree -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WindowStored
open Finset

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Extrapolate (score)
open NativeParity (offset)
open WindowBatch (Near)
open NativeWord (ones)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover (radiusAt)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers)
open PolynomialStored (Exact lottery best fixed_score pull native_large)
open WindowGap (digits price Within Slow exampleDegree)

/-! ## The active row comparison on the actual stored wires -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "W" => (K ^ 2)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredView (native k) (dimension k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" r:arg => UniformInterval.sample (modulus k) r (retries k)
local notation "Mass" d:arg => WindowGap.mass d
local notation "Positions" => Set (Fin (count k))
local notation "Len" d:arg => WindowGap.size d
local notation "t₀" d:arg => WindowGap.blocks k d
local notation "L₀" => ((k+1)/2)

def Restricted (s : Ks) (J : Positions) (L d : ℕ) (D : offer) :=
  lottery (fun f ↦ t₀ d * Mass d ≤ (ones s).card →
    WindowBatch.Local s J W L (digits k) (Len d) (t₀ d) d (fun X ↦ f (save X))) D

variable (r : ℕ) {L d : ℕ}

theorem selected (hk : 1 ≤ k) (hl : digits k ≤ L) (hw : L ≤ W) (hd : Within k d)
    (J : Ks → Positions) (Y Z : Move) (D : Ks → offer)
    (h : ∀ s, Restricted k s (J s) L d (D s))
    (he : ∀ s, Near (J s) L (offset s (Y s-Z s))) :
    (𝔼 s, |law k (µ r) Y s (D s) - law k (µ r) Z s (D s)|) ≤ price k L (t₀ d) r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose f hf h₀ using fun s ↦ best (h s)
    (PolynomialStored.fixed k (µ r) Y s) (PolynomialStored.fixed k (µ r) Z s)
  simp only [fixed_score] at h₀
  refine (expect_le_expect fun s _ ↦ h₀ s).trans ?_
  exact WindowBatch.selected r (retries k) (WindowGap.valid k hl hw hd)
    (WindowGap.active k hk d) J Y Z (fun s X ↦ f s (save X)) hf he

theorem between (hk : 1 ≤ k) (hl : digits k ≤ L₀) (hd : Within k d)
    (Y Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Exact wire d) (D s)) :
    (𝔼 s, |law k (µ r) Y s (D s) - law k (µ r) Z s (D s)|) ≤ price k L₀ (t₀ d) r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose f hf he using fun s ↦ best (h s)
    (PolynomialStored.fixed k (µ r) Y s) (PolynomialStored.fixed k (µ r) Z s)
  simp only [fixed_score] at he
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  exact WindowBatch.between r (retries k) (WindowGap.standard k hl hd)
    (WindowGap.active k hk d) Y Z _ (fun s ↦ pull k (hf s))

theorem uniform (hk : 1 ≤ k) (hl : digits k ≤ L₀) (hd : Within k d)
    (Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Exact wire d) (D s)) :
    (𝔼 s, |law k (µ r) Z s (D s) - score fair (D s)|) ≤ price k L₀ (t₀ d) r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose f hf he using fun s ↦ best (h s) (PolynomialStored.fixed k (µ r) Z s) fair
  simp only [fixed_score] at he
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  simp only [NativePublic.ideal_eq]
  exact WindowBatch.uniform r (retries k) (WindowGap.standard k hl hd)
    (WindowGap.active k hk d) Z _ (fun s ↦ pull k (hf s))

theorem advantage_le (hk : 1 ≤ k) (hl : digits k ≤ L₀) (hd : Within k d)
    (D : offer) (h : lottery (Exact wire d) D) :
    advantage g N pub (µ r) D ≤ price k L₀ (t₀ d) r := by
  change |score (GSWOneCircular.real g N pub (µ r)) D -
    score (GSWOneCircular.zero g N pub (µ r)) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (between k r hk hl hd mark 0 (fun _ ↦ D) (fun _ ↦ h))

end

/-! ## Only high columns with a nonzero product -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index product levelRow signal_product at_level at_public)
open GSWQuadraticPreimageGSW
section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "W" => (K ^ 2)
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "µ" r:arg => UniformInterval.sample (modulus k) r (retries k)
local notation "Positions" => Set (Fin (count k))
local notation "t₀" d:arg => WindowGap.blocks k d
local notation "signaled" => Worst.PublicRelation.Lifted.factor k
local notation "R" => ZMod (modulus k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "row" => publicColumn (native k) (n := N) (p := pub)

def targets (L : ℕ) (s : Ks) : Positions :=
  {c | ∃ (i : Index k) (h : Level), signaled i s = true ∧ L < h.val ∧ c = levelRow k i h}

theorem exterior (s : Ks) (L : ℕ) (j : Fin pub) : row j ∉ targets k L s := by
  rintro ⟨i,h,_,_,he⟩
  have hi := congrArg Fin.val he
  simp only [publicColumn,levelRow,Fin.val_castAdd,Fin.val_natAdd] at hi
  omega

theorem small_phase (s : Ks) (L : ℕ) :
    Near (targets k L s) L (offset s (mark s)) := by
  rw [NativePatch.stamp_offset,← signal_product]
  let ok (x : R) := (LatticeCrypto.centeredRepr x).natAbs ≤ 2^L
  have hu : ∀ a : ℤ, a.natAbs ≤ 2^L → ok (a:R) :=
    fun a ha ↦ (centeredRepr_intCast_natAbs_le a).trans ha
  have hz : ok 0 := by simpa using hu 0 (by simp)
  have hp (h : Level) (hh : h.val ≤ L) :
      ok ((2:R)^h.val) ∧ ok (-((2:R)^h.val)) := by
    have hb : ((2:ℤ)^h.val).natAbs ≤ 2^L := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hh
    simpa using And.intro (hu _ hb) (hu (-((2:ℤ)^h.val)) (by simpa using hb))
  intro c
  refine NativePad.columns k (P := fun j ↦ j ∉ targets k L s →
    ok ((Worst.PublicRelation.Lifted.gadgetBlock k *ᵥ product k s) j)) ?_ ?_ c
  · intro j _
    rw [at_public]
    exact hz
  intro i u h hn
  rw [at_level,product]
  by_cases hi : signaled (i,u) s = true
  · have hh : h.val ≤ L := le_of_not_gt (fun he ↦ hn ⟨(i,u),h,hi,he,rfl⟩)
    rw [ite_eq_left hi,mul_one]
    split
    · exact (hp h hh).1
    exact (hp h hh).2
  rw [ite_eq_right hi,mul_zero]
  exact hz

theorem controls (r L d : ℕ) (hk : 1 ≤ k) (hl : digits k ≤ L)
    (hw : L ≤ W) (hd : Within k d) (D : offer)
    (h : ∀ s, Restricted k s (targets k L s) L d D) :
    advantage g N pub (µ r) D ≤ price k L (t₀ d) r := by
  change |score (GSWOneCircular.real g N pub (µ r)) D -
    score (GSWOneCircular.zero g N pub (µ r)) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans
    (selected k r hk hl hw hd _ mark 0 (fun _ ↦ D) h ?_)
  intro s
  simpa only [Pi.zero_apply,sub_zero] using small_phase k s L

end

end

/-! ## Growing binary degree on both reusable samplers -/

section

def Allowed (D : Observers) :=
  ∃ d : ℕ → ℕ, Slow d ∧ ∀ᶠ i in atTop, lottery (Exact (wires i) (d i)) (D i)

theorem secure {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (D : Observers) (h : Allowed D) :
    DigitSlice.Secure (fun i ↦ UniformInterval.sample (modulus i) (r i) (retries i)) D := by
  obtain ⟨d,hd,hD⟩ := h
  refine negligible_of_eventuallyLE ?_ (WindowGap.ordinary (WindowGap.enough hd) hr)
  filter_upwards [eventually_ge_atTop 1,WindowGap.short,WindowGap.eventual hd,hD]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (advantage_le i (r i) hi hl h₁ _ he)

theorem informed {r d : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (hd : Slow d) (D : ∀ i, Bits (dimension i) → ViewObserver i)
    (h : ∀ᶠ i in atTop, ∀ s, lottery (Exact (wires i) (d i)) (D i s))
    (Z : ∀ i, Bits (dimension i) → HelperEntropy.Observation i) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, |law i
      (UniformInterval.sample (modulus i) (r i) (retries i)) (Z i) s (D i s) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (D i s)|)) := by
  refine negligible_of_eventuallyLE ?_ (WindowGap.ordinary (WindowGap.enough hd) hr)
  filter_upwards [eventually_ge_atTop 1,WindowGap.short,WindowGap.eventual hd,h]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (uniform i (r i) hi hl h₁ _ _ he)

def OnControls (j : ℕ → ℕ) (D : Observers) :=
  ∃ d : ℕ → ℕ, Slow d ∧
    ∀ᶠ i in atTop, ∀ s, Restricted i s (targets i (j i) s) (j i) (d i) (D i)

theorem high_masks (D : Observers) (h : OnControls WindowGap.first D) :
    DigitSlice.Secure IntervalCover.noise D := by
  obtain ⟨d,hd,hD⟩ := h
  refine negligible_of_eventuallyLE ?_ (WindowGap.interval (WindowGap.enough hd))
  filter_upwards [eventually_ge_atTop 1,WindowGap.above,WindowGap.eventual hd,hD]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (controls i (radiusAt i) _ _ hi hl (Nat.sub_le _ _) h₁ _ he)

theorem original_controls (D : Observers) (h : OnControls (fun i ↦ (i+1)/2) D) :
    DigitSlice.Secure fresh D := by
  obtain ⟨d,hd,hD⟩ := h
  refine negligible_of_eventuallyLE ?_ (WindowGap.ordinary (WindowGap.enough hd)
    (Eventually.of_forall native_large))
  filter_upwards [eventually_ge_atTop 1,WindowGap.short,WindowGap.eventual hd,hD]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (controls i (wideRadius i) _ _ hi hl
    ((Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _)) h₁ _ he)

theorem original : Operational.Reusable fresh ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure fresh D :=
  ⟨Operational.native_correct,secure (Eventually.of_forall native_large)⟩

theorem explicit (D : Observers)
    (h : ∀ᶠ i in atTop, lottery (Exact (wires i) (exampleDegree i)) (D i)) :
    DigitSlice.Secure fresh D ∧ DigitSlice.Secure IntervalCover.noise D := by
  have hh : Allowed D := ⟨_,WindowGap.example_slow,h⟩
  exact ⟨original.2 D hh,secure PolynomialGap.large D hh⟩

theorem family : Operational.Reusable IntervalCover.noise ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure IntervalCover.noise D :=
  ⟨Operational.interval_correct,secure PolynomialGap.large⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowStored
