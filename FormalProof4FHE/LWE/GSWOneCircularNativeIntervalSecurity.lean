import FormalProof4FHE.LWE.GSWOneCircularNativeIntervalAffine

/-! # Security with a shorter interval hidden at each reference -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeInterval
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW
open NativeHints (Edge expose reference baseLevel upperPart highCount address relevant)
open NativeList (sample weights digit Tape)
open NativeBand (references level read)
open NativeXor (Fits bit val)

/-! ## The conditional security bound for arbitrary blocks and interval widths -/

section

variable (k : ℕ)

variable (T : Finset (Fin (dimension k)))

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "C" => (fun s ↦ NativeHints.body k T s + upperPart k T s)

variable (g : ℕ)
local notation "Half" => (2^g : ℕ)
local notation "Coins" => NativeHints.Edge k T → NativeList.Tape (2^g)

def Room (a : ℕ) :=
  1 ≤ g ∧ g+1 ≤ highCount k ∧ ∃ r, reserve k + a + r ≤ T.card ∧
    4 * T.card.choose 2 ≤ r * (2^g)^2

theorem covered {a : ℕ} (h : Room k T g a) (f : ViewObserver k) (hf : Reads k T g a f) :
    NativeList.Covered k f C := by
  obtain ⟨hg,hg',r,hr,hc⟩ := h
  have hh : 2 ≤ Half := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  refine ⟨Fin (2^r),Coins,inferInstance,inferInstance,inferInstance,inferInstance,
    mass k T g,outcome k T g,?_,?_,?_,?_,local_test k T g hg' hr f hf⟩
  · exact fun s z ↦ NativeList.weights_nonneg hh _ _ z
  · exact fun s ↦ NativeList.weights_one hh _ _
  · intro s
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    exact NativeList.weights_two hh (by rwa [NativeHints.edge_card]) _ _
  intro s F
  rw [resample k T g hg' F]
  exact Finset.expect_congr rfl fun b _ ↦
    NativeList.exact_law hh (bits₁ k T s) (bits₂ k T s) (fun v ↦ F (write k T g b v))

theorem sufficient {a : ℕ} (h : Room k T g a) (f : ViewObserver k)
    (hf : Reads k T g a f) : NativeList.Approx k f (NativeHints.penalty k) :=
  ⟨C,covered k T g h f hf,NativeHints.erase_lower k f T⟩

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ U d a,
      Room i U d a ∧ Reads i U d a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply NativeList.family hl P f hf NativeHints.penalty_small
  filter_upwards [ha] with i hi
  obtain ⟨U,d,a,h,hf⟩ := hi
  exact sufficient i U d h _ hf

end

/-! ## A half-logarithmic interval for each unordered pair -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

variable (g : ℕ)

def exponent (t : ℕ) := Nat.log 2 t / 2 + 2

theorem square_width (t : ℕ) : 4*t ≤ (2^exponent t)^2 := by
  have hl : t ≤ 2^(Nat.log 2 t + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two t).le
  refine (Nat.mul_le_mul_left 4 hl).trans ?_
  rw [show 4 = 2^2 by decide,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold exponent; omega)

theorem capacity {a : ℕ} (ht : 2 * (reserve k + a) ≤ T.card) :
    4 * T.card.choose 2 ≤ (T.card - (reserve k + a)) * (2^exponent T.card)^2 := by
  let t := T.card
  let r := t - (reserve k + a)
  have he : t ≤ 2*r := by unfold r t; omega
  calc
    _ ≤ 2 * (t * (t-1)) := by rw [Nat.choose_two_right]; unfold t; omega
    _ ≤ 2 * ((2*r) * t) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul he (Nat.sub_le _ _))
    _ = r * (4 * t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r (square_width _)

theorem growth (hk : 64 ≤ k) : N < 2^k := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have he := Nat.pow_le_pow_left (show 8*(i+1+1) ≤ 9*(i+1) by omega) 5
    rw [mul_pow,mul_pow] at he
    rw [pow_succ 2 i]
    norm_num at he
    omega

theorem fits (hk : 64 ≤ k) {a : ℕ} (ht : 2 * (reserve k + a) ≤ T.card) :
    Room k T (exponent T.card) a := by
  have he : T.card ≤ N := (Finset.card_le_univ T).trans (Fintype.card_fin N).le
  have hp : 0 < N := (by rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]; positivity)
  have hl := (Nat.log_mono_right (b := 2) he).trans_lt
    (Nat.log_lt_of_lt_pow hp.ne' (growth k hk))
  refine ⟨by unfold exponent; omega,?_,_,?_,capacity k T ht⟩
  · rw [NativeHints.high_count k (by omega)]
    unfold exponent
    omega
  omega

def length := exponent T.card + 1

theorem complete : Function.Injective (fun b : Body ↦ (expose k T b,
    NativeBand.read k (references k T) (fun _ ↦ length k T) b,NativeBand.window k T (length k T) b)) :=
  NativeBand.complete k T (Finset.Subset.refl _) (length k T)

def Allowed (a : ℕ) (f : ViewObserver k) := Reads k T (exponent T.card) a f

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)), ∃ a,
      2 * (reserve i + a) ≤ U.card ∧ Allowed i U a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply family hl P f hf
  filter_upwards [ha,eventually_ge_atTop 64] with i hi hk
  obtain ⟨U,a,h,hf⟩ := hi
  exact ⟨U,_,a,fits i U hk h,hf⟩

theorem first_block (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, Allowed i (NativeBand.block i 0) 0 (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [ha,NativeBand.block_room] with i hi he
  exact ⟨_,0,(NativeBand.size i 0 (by omega)).ge,hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeInterval
