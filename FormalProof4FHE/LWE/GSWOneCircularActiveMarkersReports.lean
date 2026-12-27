import FormalProof4FHE.LWE.GSWOneCircularActiveMarkersGates

/-! # Tests for an adaptive list of unread marker bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers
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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open ActiveShift (leave Good)

/-! ## Composing the report and observer with the marker map -/

section

variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "Plan" => Bool → Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)
local notation "Act" => Bool → Bits l → ViewObserver k
local notation "rsv" => NativeMoment.reserve k
local notation "Report" => StoredParity.Circuit.View k → (Fin h ↪ Fin l)
noncomputable abbrev build (L : Pool) (p : Entry) (J : Marks) (D : offer) : Act :=
  fun c w ↦ D ∘ mapView k L p J c w

noncomputable abbrev report (L : Pool) (p : Entry) (J : Marks) (E : Report) : Plan :=
  fun c w ↦ E ∘ mapView k L p J c w

def Checks (u t : ℕ) (E : Report) :=
  ∀ y, Builds S {fun X ↦ decide (¬Good u y (E X))} t

def Reads (L : Pool) (p : Entry) (J : Marks) (h t : ℕ) (D : offer) :=
  ∃ E : O → (Fin h ↪ Fin l),
    Checks k rsv t E ∧ MarkerReports.Stable k L p J E D

theorem reader_size (L : Pool) (p : Entry) (J : Marks) (D : offer) (hd : Mixture S D b)
    (c : Bool) (w : Coins) : Mixture S (build k L p J D c w) (charge.eval k+b) :=
  RequestGates.feed_random (dynamic k L p J c w) hd

theorem test_size (L : Pool) (p : Entry) (J : Marks) (E : Report) (ht : Checks k rsv b E) :
    ActiveShift.Tests k rsv (charge.eval k+b) (report k L p J E) := by
  intro c w y
  have hb := RequestGates.feed (dynamic k L p J c w) (ht y)
  exact hb

theorem constant_input (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (c : Bool) (X : O) :
    ∃ Y, ∀ w, mapView k L p J c w X = MarkerReports.input k L p J Y w := by
  let A := (readRaw X).1
  let v := (readRaw X).2 - correction k p J (fun _ ↦ c) (read k p J A)
  refine ⟨(draw k L p J A (fun _ ↦ false),v),fun w ↦ ?_⟩
  rw [map_eq,MarkerReports.replay k L p hp]

theorem stable (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (D : offer) (E : Report) (he : MarkerReports.Stable k L p J E D) :
    ActiveShift.Stable k (report k L p J E) (build k L p J D) := by
  intro c w X v
  obtain ⟨Y,hY⟩ := constant_input k L p hp J c X
  simp only [report,build,Function.comp_apply,vote,hY]
  exact he Y w v

end

/-! ## A threshold circuit from the unread-position indicators -/

section

variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k

local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l

local notation "Report" => StoredParity.Circuit.View k → (Fin h ↪ Fin l)
open RequestGates (Gate)

def Known (t : ℕ) (E : Report) :=
  ∀ i, Builds S {fun X ↦ decide (i ∈ Set.range (E X))} t

def marked (y : Coins) (e : Aux) :=
  (Finset.univ.map e).filter (fun i ↦ y i = true)

theorem marked_card (y : Coins) (e : Aux) :
    (marked y e).card = (ones (y ∘ e)).card := by
  have he : marked y e = (ones (y ∘ e)).map e := by
    ext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp [marked,ones]
    simp [marked,Finset.mem_map,show ∀ j, e j ≠ i from fun j h ↦ hi ⟨j,h⟩]
  rw [he,Finset.card_map]

theorem marked_gate (E : Report) (he : Known k b E) (y : Coins) (i : Fin l) :
    Builds S {fun X ↦ decide (i ∈ marked y (E X))} (b+0+1) := by
  have hm : Gate S (fun X ↦ i ∈ Set.range (E X)) b :=
    ⟨_,he i,fun _ ↦ by simp⟩
  apply Gate.out
  refine (hm.conj (RequestGates.fixed (y i = true))).transport (fun X ↦ ?_)
  simp [marked,Finset.mem_map,Set.mem_range]

theorem checks (E : Report) (he : Known k b E) :
    Checks k u (NativeAdaptive.counter l (b+0+1)+1) E := by
  intro y
  have ht := NativeAdaptive.count_gate (fun X ↦ marked y (E X)) (marked_gate k E he y) u
  have hc : Gate S (fun X ↦ Good u y (E X)) (NativeAdaptive.counter l (b+0+1)) :=
    ⟨_,ht,fun _ ↦ by simp [marked_card,Good]⟩
  exact hc.neg.out

noncomputable def countPoly (P : Polynomial ℕ) :=
  size * (size * (P+1+1) + size*(4*size+2)) + size + 1

theorem count_eval (P : Polynomial ℕ) :
    (countPoly P).eval k = NativeAdaptive.counter N (P.eval k + 0 + 1) + 1 := by
  simp only [countPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq,NativeAdaptive.counter,adder,Nat.add_zero]

theorem from_membership (P : Polynomial ℕ) (hl : l ≤ N) (E : Report)
    (he : Known k (P.eval k) E) : Checks k u ((countPoly P).eval k) E := by
  intro y
  refine (checks k (u := u) E he y).budget ?_
  rw [count_eval]
  unfold NativeAdaptive.counter adder
  gcongr

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers
