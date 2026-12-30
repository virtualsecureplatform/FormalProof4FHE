import FormalProof4FHE.LWE.GSWOneCircularParityCircuitApproximation
import FormalProof4FHE.LWE.GSWOneCircularWindowBlockSecurity
import FormalProof4FHE.LWE.GSWOneCircularMaskLayersParameters

/-! # Fresh GSW security for growing depth and shared parity circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityDepth
open Finset

open MajorityAgreement (parity)
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Extrapolate (score)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law)
open DigitSlice (Observers)
open PolynomialStored (lottery fixed_score native_large)
open WindowGap (digits price Within Slow)

open IntervalCover (noise)
open GSWQuadraticPreimageGSW
open PrecisionBudget (span)
open FreeSet (rounds)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open ParityCircuit (Reader charge)

/-! ## Superpolynomial gate count and growing parity depth -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "w" => width (FreeSet.index k)
local notation "L" => span k
local notation "R" => rounds k

def depth := MaskLayers.depth k / 2
def checks := 2 * w
def gates := 2 ^ w
def budget := checks k ^ (depth k + 1)

theorem depth_le : 2 * depth k * R ≤ 5 * L :=
  (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans (MaskLayers.depth_le k)

theorem checks_pos : 1 ≤ checks k := by
  change 1 ≤ 2 * (FreeSet.index k + 1)^2
  have h : 0 < (FreeSet.index k + 1)^2 := by positivity
  omega

theorem gate_charge : charge (checks k) (gates k) = 2 * (1/2:ℝ)^w := by
  unfold charge checks gates
  rw [Nat.cast_pow,Nat.cast_ofNat,two_mul w,pow_add,mul_assoc,← mul_assoc ((2:ℝ)^w),
    ← mul_pow,show (2:ℝ) * (1/2) = 1 by norm_num,one_pow,one_mul]

theorem half_power : (checks k ^ depth k)^2 ≤
    (2*(8*w)+1)^(MaskLayers.depth k) := by
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left (show checks k ≤ 2*(8*w)+1 by unfold checks; omega) _).trans ?_
  exact Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)

theorem within (c : ℕ) (hl : 1 ≤ L) (hr : 64*c ≤ R)
    (h : MaskLayers.groups w (MaskLayers.depth k) * w ≤ N) :
    c*(L+1)*(budget k + 1)^2 ≤ K^5 := by
  have hb : 1 ≤ budget k := Nat.one_le_pow _ _ (checks_pos k)
  have hc : 32*c*(L+1) ≤ w := by
    refine le_trans ?_ (FreeSet.below k)
    have := Nat.mul_le_mul_left L hr
    nlinarith only [this,Nat.mul_le_mul_left c hl]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← size_eq]
  refine le_trans ?_ h
  calc
    2 * (c*(L+1)*(budget k + 1)^2) ≤ 2 * (c*(L+1)*(2*budget k)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _))
    _ = (32*c*(L+1)) * w^2 * (checks k ^ depth k)^2 := by
      rw [budget,pow_succ]
      unfold checks
      ring
    _ ≤ w * w^2 * (2*(8*w)+1)^(MaskLayers.depth k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (half_power k)
    _ = MaskLayers.groups w (MaskLayers.depth k) * w := by
      unfold MaskLayers.groups
      ring

end

theorem growing : Tendsto depth atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [MaskLayers.growing.eventually (eventually_ge_atTop (c*2))] with i hi
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hi

theorem approaches (c : ℕ) :
    ∀ᶠ i in atTop, (5*c-1)*span i ≤ c*(2*depth i)*rounds i := by
  by_cases hc : c = 0
  · subst c
    simp
  filter_upwards [MaskLayers.approaches (2*c),MaskLayers.little (2*c)] with i hi hl
  have ha : 2*c*rounds i ≤ span i :=
    (Nat.mul_le_mul_left _ (by unfold MaskLayers.digits; omega : rounds i ≤ MaskLayers.digits i)).trans hl
  have he : MaskLayers.depth i ≤ 2*depth i + 1 := by unfold depth; omega
  have hx := Nat.mul_le_mul_left (2*c*rounds i) he
  rw [Nat.sub_mul] at hi ⊢
  have h₁ : span i ≤ 5*c*span i := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : span i ≤ 5*(2*c)*span i := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.one_mul] at hi ⊢
  have ha' := hi.trans hx
  ring_nf at ha ha' h₁ h₂ ⊢
  omega

theorem slow : Slow budget := by
  intro c
  filter_upwards [FreeSet.ready,FreeSet.growing.eventually (eventually_ge_atTop (64*c)),
    MaskLayers.supports] with i hi hr hh
  exact within i c (hi.2.1.trans (Nat.log_le_self _ _)) hr (hh _ le_rfl).2

theorem small : negligible (fun i ↦ ENNReal.ofReal (charge (checks i) (gates i))) := by
  simpa only [gate_charge,Polynomial.eval_ofNat,Nat.cast_ofNat] using!
    scaled 2 FreeSet.decay

theorem super (c : ℕ) : ∀ᶠ i in atTop, i^c < gates i := by
  filter_upwards [eventually_ge_atTop 2,FreeSet.growing.eventually (eventually_ge_atTop (2*(c+1)))]
    with i hi hr
  have h : 1 ≤ i := by omega
  refine lt_of_lt_of_le ?_ (FreeSet.power i c h hr)
  exact lt_mul_of_one_lt_right (by positivity) hi

/-! ## Both reusable noise laws for stored readers with shared gates -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredView (native k) (dimension k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" r:arg => UniformInterval.sample (modulus k) r (retries k)
local notation "t₀" d:arg => WindowGap.blocks k d
local notation "L₀" => ((k+1)/2)

def Admissible {X : Type} (B : Signals X) (D : X → ProbComp Bool) :=
  lottery (Reader B (checks k) (gates k) (budget k)) D

theorem circuit {X : Type} {B : Signals X} {f : X → Bool} {d n e : ℕ}
    (hn : n ≤ gates k) (hd : d ≤ depth k) (he : e ≤ checks k)
    (hf : ParityCircuit.Circuit B n d e f) :
    Reader B (checks k) (gates k) (budget k) f := by
  obtain ⟨a,T,ha,hT,hh⟩ := ParityCircuit.reader (checks_pos k) hf
  refine ⟨a,T,ha.trans hn,hT,.mono hh ?_⟩
  rw [budget,pow_succ']
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (checks_pos k) hd)

theorem layered {X : Type} {B : Signals X} {D : X → ProbComp Bool} {d n e : ℕ}
    (hn : n ≤ gates k) (hd : d ≤ depth k) (he : e ≤ checks k)
    (h : lottery (ParityCircuit.Circuit B n d e) D) : Admissible k B D := by
  obtain ⟨I,inst,p,f,hp,ht,hf,hs⟩ := h
  exact ⟨I,inst,p,f,hp,ht,fun i ↦ circuit k hn hd he (hf i),hs⟩

variable (r : ℕ)

theorem uniform (hk : 1 ≤ k) (hl : digits k ≤ L₀) (hd : Within k (budget k))
    (Z : Move) (D : Ks → offer) (h : ∀ s, Admissible k wire (D s)) :
    (𝔼 s, |law k (µ r) Z s (D s) - score fair (D s)|) ≤
      price k L₀ (t₀ (budget k)) r + charge (checks k) (gates k) := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose F hF he using fun s ↦ ParityCircuit.reduce
    (PolynomialStored.fixed k (µ r) Z s) fair (h s)
  simp only [fixed_score] at he
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add_left (WindowStored.uniform k r hk hl hd Z F hF) _

theorem cost (hk : 1 ≤ k) (hl : digits k ≤ L₀) (hd : Within k (budget k))
    (D : offer) (h : Admissible k wire D) :
    advantage g N pub (µ r) D ≤
      price k L₀ (t₀ (budget k)) r + charge (checks k) (gates k) := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨F,hF,he⟩ := ParityCircuit.reduce
    (GSWOneCircular.real g N pub (µ r)) (GSWOneCircular.zero g N pub (µ r)) h
  exact he.trans (add_le_add_left (WindowStored.advantage_le k r hk hl hd F hF) _)

end

def Allowed (D : Observers) := ∀ᶠ i in atTop, Admissible i (wires i) (D i)

theorem secure {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (D : Observers) (h : Allowed D) :
    DigitSlice.Secure (fun i ↦ UniformInterval.sample (modulus i) (r i) (retries i)) D := by
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (WindowGap.ordinary (WindowGap.enough slow) hr) small)
  filter_upwards [eventually_ge_atTop 1,WindowGap.short,WindowGap.eventual slow,h]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (cost i (r i) hi hl h₁ _ he)

theorem informed {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (D : ∀ i, Bits (dimension i) → ViewObserver i)
    (h : ∀ᶠ i in atTop, ∀ s, Admissible i (wires i) (D i s))
    (Z : ∀ i, Bits (dimension i) → HelperEntropy.Observation i) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, |law i
      (UniformInterval.sample (modulus i) (r i) (retries i)) (Z i) s (D i s) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (D i s)|)) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (WindowGap.ordinary (WindowGap.enough slow) hr) small)
  filter_upwards [eventually_ge_atTop 1,WindowGap.short,WindowGap.eventual slow,h]
    with i hi hl h₁ he
  exact ENNReal.ofReal_le_ofReal (uniform i (r i) hi hl h₁ _ _ he)

theorem original : Operational.Reusable fresh ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure fresh D :=
  ⟨Operational.native_correct,secure (Eventually.of_forall native_large)⟩

theorem family : Operational.Reusable noise ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure noise D :=
  ⟨Operational.interval_correct,secure PolynomialGap.large⟩

end FormalProof4FHE.LWE.GSWOneCircular.ParityDepth
