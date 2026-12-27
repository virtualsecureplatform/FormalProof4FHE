import FormalProof4FHE.LWE.GSWOneCircularShortCliqueSignal

/-! # A smaller perturbed set and its full-game comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ShortClique

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

/-! ## Support sizes and an extra bit budget -/

section

def start (k : ℕ) := (3*(k+1)+1) / 2
def bonus (k : ℕ) := (order k / 4) * (k+1)

theorem start_eq (k : ℕ) :
    3*(k+1) ≤ 2*start k ∧ 2*start k ≤ 3*(k+1)+1 := by unfold start; omega

theorem double (k h : ℕ) : bits k (2*h) ≤ bits k h + 1 := by
  have hv := CountTails.capacity k h
  have hn : 0 < radix k h := NeZero.pos _
  have hh : 2*(2*h)*exponent k < (2*radix k h)*(2*radix k h) := by
    nlinarith only [hv,Nat.mul_pos hn hn]
  apply Nat.clog_le_of_le_pow
  rw [pow_succ,mul_comm (2 ^ bits k h)]
  exact Nat.sqrt_lt.mpr hh

theorem supply {k h : ℕ} (hk : 4096 ≤ k) (hg : 1 ≤ order k) (hh : h ≤ reachFar k) :
    2^(FreshSphere.bits k * h) ≤ (dimension k - h).choose h := by
  have he := Nat.mul_le_mul_right (k+1) (FreshSphere.places k hg)
  have ha : h * 2^FreshSphere.bits k ≤ (k+1)^5 := by
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [reachFar,mul_right_comm,pow_succ (k+1) 4]
    exact he
  have ht : 2*h ≤ (k+1)^5 := by
    unfold reachFar at hh
    have hu : 2*h ≤ (k+1)^2 := by nlinarith
    exact hu.trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [pow_mul]
  apply FreshSphere.choose_lower
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  omega

def price (k h : ℕ) := bonus k + ((bits k (2*h)+1) * twoWidths (atRoot k) + 2*k)

theorem near (k h : ℕ) (hk : 4096 ≤ k) (hg : 256 ≤ order k) (hh : h ≤ reachFar k) :
    3*start k + price k h ≤ FreshSphere.bits k * start k := by
  let g := order k
  let d := twoWidths (atRoot k)
  let b := bits k (2*h) + 1
  have hb : 8*b ≤ 5*g+48 := by
    have hu := HiddenPositions.short k h (by omega) hh
    unfold b g
    have := double k h
    omega
  have hv := Nat.mul_le_mul hb (FreshSphere.aux k hk)
  change 8*b * (2*d) ≤ (5*g+48) * (17*(k+1)) at hv
  have he : 16*(6+g/4+2) + (5*g+48)*17 ≤ 24 * FreshSphere.bits k := by
    unfold FreshSphere.bits g
    omega
  have ht := Nat.mul_le_mul_right (k+1) he
  have hl := Nat.mul_le_mul_left (FreshSphere.bits k) (start_eq k).1
  have hh' : start k ≤ 2*(k+1) := by have := start_eq k; omega
  change 3 * start k + (g/4*(k+1)+(b*d+2*k)) ≤ FreshSphere.bits k * start k
  nlinarith only [hh',hl,hv,ht]

theorem far (k h : ℕ) (hk : 4096 ≤ k) (hg : 256 ≤ order k) (hh : 2*h ≤ dimension k) :
    3*reachFar k + price k h ≤ FreshSphere.bits k * reachFar k := by
  let g := order k
  let d := twoWidths (atRoot k)
  let b := bits k (2*h)+1
  have hv := Nat.mul_le_mul (HiddenPositions.long k (2*h) hh) (FreshSphere.aux k hk)
  change b * (2*d) ≤ (5*g+8) * (17*(k+1)) at hv
  have he : 2*(48+g/4+2) + (5*g+8)*17 ≤ 32 * FreshSphere.bits k := by
    unfold FreshSphere.bits g
    omega
  have ht := Nat.mul_le_mul_right (k+1) he
  change 3 * (16*(k+1)) + (g/4*(k+1)+(b*d+2*k)) ≤ FreshSphere.bits k * (16*(k+1))
  nlinarith only [hv,ht]

end

/-! ## A uniform advice allowance for all intermediate supports -/

section

theorem fits {k h a : ℕ} (hk : 4096 ≤ k) (hg : 256 ≤ order k)
    (hl : start k ≤ h) (hu : 8*h ≤ dimension k) (ha : a ≤ 2 ^ bonus k) :
    Fits k h (twoWidths (atRoot k)) a := by
  have hs : start k ≤ reachFar k := by
    have := start_eq k
    unfold reachFar
    omega
  have ht : (few (dimension k) h).card * 2^price k h ≤ (dimension k).choose (2*h) := by
    by_cases he : h ≤ reachFar k
    · refine CliqueRange.extend (m := start k) (SparseClique.tokens _ _ (by omega) ?_) hl hu
      exact (Nat.pow_le_pow_right (by decide) (near _ _ hk hg he)).trans
        (supply hk (by omega) hs)
    refine CliqueRange.extend (m := reachFar k) (SparseClique.tokens _ _ (by omega) ?_) (by omega) hu
    exact (Nat.pow_le_pow_right (by decide) (far _ _ hk hg (by omega))).trans
      (supply hk (by omega) le_rfl)
  rw [Fits,Enough,mul_assoc]
  rw [price,pow_add] at ht
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)).trans ht

theorem room : ∀ᶠ i in atTop,
    8 * start i ≤ dimension i ∧
      ∀ h a, start i ≤ h → 8*h ≤ dimension i → a ≤ 2^bonus i →
        Fits i h (twoWidths (atRoot i)) a := by
  filter_upwards [FreshSphere.room,eventually_ge_atTop 4096,eventually_ge_atTop (2^256)]
    with i hi hk hg
  have hl : 256 ≤ order i := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs := hi.1
  unfold FreshSphere.radius at hs
  have := start_eq i
  exact ⟨by omega,fun h a ↦ fits hk hl⟩

theorem charge_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (twoWidths (atRoot i)) (ε i))) := by
  have hr := HiddenPositions.risk_small _ (LocalReserve.sizes twoWidths twoWidths_fits)
  have hu := FreshEntropy.small (negligible_ofReal_add he hr)
  simp only [charge,add_comm ((1/2:ℝ)^_),← add_assoc]
  exact negligible_ofReal_add hu hu

end

/-! ## Changing only pairs with both endpoints in the hidden set -/

section

theorem all (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (h : ℕ)
        (a : Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
        (u : Bits (dimension i) → Finset (Fin (dimension i)) → J)
        (D : SparseClique.Code (dimension i) h × J → ViewObserver i)
        (z : SparseClique.Code (dimension i) h × J → StoredParity.Circuit.Correction.Affine.Body i)
        (Z : SparseClique.Code (dimension i) h × J → HelperEntropy.Observation i),
        start i ≤ h → 8*h ≤ dimension i → Fintype.card J ≤ 2^bonus i →
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        gap i h a u D z Z ≤ ε i := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl P
  refine ⟨_,charge_small he,?_⟩
  filter_upwards [h,room] with i hi hr
  intro J _ j a u D z Z hj ht hc hD
  exact finite i hi (by omega) (hr.2 _ _ hj ht hc) a u D z Z hD

theorem uniform (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (h : ℕ) (D : ViewObserver i),
        start i ≤ h → 8*h ≤ dimension i →
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ z a, changeGap i h D z a ≤ ε i := by
  obtain ⟨ε,he,h⟩ := all hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro j D hj ht hD z a
  rw [constant]
  exact hi Unit j a _ _ _ _ hj ht (by rw [Fintype.card_unit]; exact Nat.one_le_two_pow)
    (fun _ ↦ hD)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "opts" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)

noncomputable def movement (h : ℕ) (D : offer) (a : opts) :=
  |𝔼 s, (fix D s s - 𝔼 U ∈ supports N (2*h), adj D s (sig s - shift k (a s U) U))|

theorem close (h : ℕ) (D : offer) (a : opts) (hn : 2*h ≤ N) :
    |adv D - movement k h D a| ≤ changeGap k h D 0 a := by
  rw [NativeHints.advantage_eq,movement,changeGap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  have hs : (supports N (2*h)).Nonempty :=
    Finset.card_pos.mp (by rw [SparseClique.size]; exact Nat.choose_pos hn)
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (fix D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  simp only [add_zero]
  exact Finset.abs_expect_le _ _

end

theorem circular_iff (hl : Hard twoWidths)
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (start i) (D i) (a i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := uniform hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh,room] with i hi hr
    apply ENNReal.ofReal_le_ofReal
    have hu := (close i (start i) (D i) (a i) (by have := hr.1; omega)).trans
      (hi _ _ le_rfl hr.1 (hD i) 0 (a i))
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortClique
