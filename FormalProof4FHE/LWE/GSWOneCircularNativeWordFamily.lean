import FormalProof4FHE.LWE.GSWOneCircularNativeWordBatch

/-! # Unconditional security for adaptive polynomial queries on mask words -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "mark" => stamp (native k) (publicSamples k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Hfee" => (1/2:ℝ)^k
local notation "Tfee" => HelperEntropy.charge k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeParity (Slice Control selectRow conditional advantage_le control_of_offset)
open HelperEntropy (displacement)

def words (i : ℕ) := (i+1)^5 / 2

def Fits (i r : ℕ) := 4^(r+1) * 8 ≤ (i+1)^3

def allowance (i r : ℕ) := words i / 4^(r+1) - (width i+i+1)

theorem enough (hk : 1 ≤ k) : 3*(words k+k) ≤ N := by
  rw [dim_formula,words]
  have h : 6*k ≤ (k+1)^5 := by
    have hh := Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 4
    rw [pow_succ]
    exact Nat.mul_le_mul (show 6 ≤ (k+1)^4 by omega) (Nat.le_succ _)
  omega

theorem room_for {r : ℕ} (h : Fits k r) :
    W + (W+k+1) ≤ words k / 4^(r+1) := by
  rw [Nat.le_div_iff_mul_le (by positivity),words,Nat.le_div_iff_mul_le (by decide)]
  have hw : W + (W+k+1) ≤ 4*(k+1)^2 := by
    change (k+1)^2 + ((k+1)^2+k+1) ≤ _
    nlinarith
  calc
    _ ≤ (4*(k+1)^2)*4^(r+1)*2 := by gcongr
    _ = 4^(r+1)*8*(k+1)^2 := by ring
    _ ≤ (k+1)^3*(k+1)^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem room {r b : ℕ} (h : Fits k r) (hb : b ≤ allowance k r) :
    Room (words k) (r+1) W b k := by
  have ht := room_for k h
  unfold allowance at hb
  rw [Room,← mul_pow,show (2:ℕ)*2=4 by decide,mul_comm]
  exact (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)

theorem width_le {r : ℕ} (h : Fits k r) : W ≤ allowance k r := by
  have := room_for k h
  unfold allowance
  omega

theorem shift_bound {r : ℕ} (h : Fits k r) : 2^(r+1) ≤ displacement k := by
  have ht : 2^(r+1) ≤ (k+1)^3 :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 8)).trans h)
  have hn : (k+1)^3 ≤ N := by
    rw [dim_formula]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact (ht.trans hn).trans ((Nat.le_mul_of_pos_right _
    (show 0 < HelperEntropy.padding k from NeZero.pos _)).trans (Nat.le_add_right _ _))

theorem eventually_fits (r : ℕ) : ∀ᶠ i in atTop, Fits i r := by
  filter_upwards [eventually_ge_atTop (4^(r+1)*8)] with i hi
  exact hi.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))

def growing (i : ℕ) := Nat.log 4 ((i+1)^3 / 8) - 1

theorem increasing : Tendsto growing atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_fits b] with i hi
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 4)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr hi)
  unfold growing
  omega

theorem growing_fits : ∀ᶠ i in atTop, Fits i (growing i) := by
  filter_upwards [eventually_fits 0] with i hi
  have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr hi
  have he := Nat.le_log_of_pow_le (by decide : 1 < 4) hh
  rw [Fits,growing,Nat.sub_add_cancel he,← Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  exact Nat.pow_log_le_self _ (by norm_num at hh; omega)

def Admits (r b : ℕ) (D : Ks → offer) :=
  ∀ s, words k ≤ (ones s).card → ∀ j, Control k j →
    ∃ e : Fin (words k) ↪ Fin N, (∀ i, s (e i) = true) ∧ Local r b j e (rawTest (D s))

noncomputable def error := (M:ℝ)*(2*(Tfee + Hfee)) + Hfee

theorem finite (hk : 1 ≤ k) {r b : ℕ} (h : Fits k r) (hb : b ≤ allowance k r)
    (D : Ks → offer) (hd : Admits k r b D) :
    conditional k D ≤ error k := by
  refine many R t (show q = 2^W by unfold modulus; rfl) (room k h hb)
    (shift_bound k h) (enough k hk) mark (fun s ↦ rawTest (D s)) ?_
  exact fun s hs j hj ↦ hd s hs j (control_of_offset k s j hj)

theorem error_small : negligible (fun k ↦ ENNReal.ofReal (error k)) := by
  have ht := DiscreteGaussianTail.half_pow_negligible
  have hu := negligible_ofReal_add HelperEntropy.charge_small ht
  have hh := scaled rowPolynomial (negligible_ofReal_add hu hu)
  simpa only [error,rowPolynomial_eval,← two_mul] using negligible_ofReal_add hh ht

abbrev Informed (i : ℕ) := Bits (dimension i) → ViewObserver i

theorem conditional_secure (D : ∀ i, Informed i)
    (hd : ∀ᶠ i in atTop, ∃ r b, Fits i r ∧ b ≤ allowance i r ∧ Admits i r b (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditional i (D i))) := by
  refine negligible_of_eventuallyLE ?_ error_small
  filter_upwards [hd,eventually_ge_atTop 1] with i hi hk
  obtain ⟨r,b,hr,hb,h⟩ := hi
  exact ENNReal.ofReal_le_ofReal (finite i hk hr hb _ h)

/-- At each control column and fixed choice of the other words,
a randomized tree may query arbitrary binary polynomials on the
selected choices, adapting the next query to previous answers. -/
def Queries (r b : ℕ) (D : offer) :=
  ∀ j, Control k j → ∀ (e : Fin (words k) ↪ Fin N) (X : Bits (words k) → Obs),
    Slice j e X → Tree r b (fun x ↦ NativeParity.accept (rawTest D) (X x))

theorem admits_queries (r b : ℕ) (D : offer) (h : Queries k r b D) :
    Admits k r b (fun _ ↦ D) := by
  intro s hs j hj
  obtain ⟨e,he⟩ := select s hs
  exact ⟨e,he,fun X hx ↦ tree_dual (h j hj e X hx)⟩

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∃ r b, Fits i r ∧ b ≤ allowance i r ∧ Queries i r b (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ ?_)
  filter_upwards [hd] with i hi
  obtain ⟨r,b,hr,hb,h⟩ := hi
  exact ⟨r,b,hr,hb,admits_queries i r b _ h⟩

theorem fixed_degree (D : ∀ i, ViewObserver i) (r : ℕ)
    (hd : ∀ᶠ i in atTop, Queries i r (allowance i r) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original D
  filter_upwards [hd,eventually_fits r] with i hi hr
  exact ⟨r,allowance i r,hr,le_rfl,hi⟩

theorem growing_original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Queries i (growing i) (width i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original D
  filter_upwards [hd,growing_fits] with i hi hr
  exact ⟨_,_,hr,width_le i hr,hi⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeWord
