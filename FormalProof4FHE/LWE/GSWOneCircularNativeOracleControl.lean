import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSecurity

/-! # Separating all columns of a chosen set of GSW controls -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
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
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

section

local notation "Y" => Affine.Body k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)
local notation "Q" => StoredParity.signal (native k) pub

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Blocks" => Finset (Fin (dimension k))

open Affine.Digits
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (at_public Index)

/-- None denotes a same-key public column. -/
def owner : Fin M → Option (Fin N) :=
  Fin.addCases (fun _ ↦ none) (fun u ↦ some (selfKeyPosition N Wg u).1)

def unopened (T : Blocks) (i : Fin M) : Bool :=
  match owner k i with
  | none => false
  | some j => decide (j ∉ T)

def restrict (T : Blocks) (s : Ks) : Ks :=
  fun i ↦ if i ∈ T then s i else false

theorem owner_public (i : Fin pub) : owner k (row i) = none := by
  simp [owner,publicColumn]

theorem owner_level (i : Index k) (d : Fin Wg) :
    owner k (levelRow k i d) = some i.1 := by
  simp [owner,levelRow,selfKeyPosition_selfKeyColumn]

theorem columns (P : Fin M → Prop) (hp : ∀ j : Fin pub, P (row j))
    (hc : ∀ (i : Index k) (d : Fin Wg), P (levelRow k i d)) (j : Fin M) : P j := by
  unfold count errorCount at j
  refine Fin.addCases hp (fun u ↦ ?_) j
  let a := selfKeyPosition N Wg u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hz := hc (a.1,a.2.1) a.2.2
  rw [levelRow,he] at hz
  exact hz

def signalFor (s t : Ks) : Y := gadgetBlock k *ᵥ message k t s

theorem restriction (s : Ks) (T U : Blocks) :
    NativeAux.mix k (unopened k T) (signalFor k s (restrict k U s)) (Q s) =
      signalFor k s (restrict k (T ∪ U) s) := by
  funext j
  apply columns k _ _ _ j
  · intro i
    simp [NativeAux.mix,unopened,owner_public,← signal_product,signalFor,at_public]
  intro i d
  by_cases ht : i.1 ∈ T
  · simp [NativeAux.mix,unopened,owner_level,ht,signalFor,← signal_product,at_level,
      message,restrict,Worst.PublicRelation.Lifted.product,Worst.PublicRelation.Lifted.factor]
  simp [NativeAux.mix,unopened,owner_level,ht,signalFor,at_level,message,restrict]

theorem col_messages (s : Ks) (T : Blocks) (j : Fin M) :
    jointMessages g (p := pub) (restrict k T s) j =
      if unopened k T j then 0 else jointMessages g (p := pub) s j := by
  unfold count errorCount at j
  refine Fin.addCases (fun i ↦ ?_) (fun u ↦ ?_) j
  · simp [jointMessages]
  simp only [unopened,owner,Fin.addCases_right,jointMessages,selfKeyMessages]
  by_cases h : (selfKeyPosition N Wg u).1 ∈ T <;> simp [h,restrict,binaryEmbed]

theorem stamp_mask (s : Ks) (T : Blocks) (i : Fin N) (j : Fin M) :
    (stamp g pub (restrict k T s)).1 i j =
      if unopened k T j then 0 else (stamp g pub s).1 i j := by
  simp only [stamp,maskShift,col_messages]
  split <;> split <;> simp_all

theorem stamp_body (s : Ks) (T : Blocks) (j : Fin M) :
    (stamp g pub (restrict k T s)).2 j =
      if unopened k T j then 0 else (stamp g pub s).2 j := by
  simp only [stamp,bodyShift,col_messages]
  split <;> split <;> simp_all

def marked (s : Ks) (x : Obs) : O := save (x + stamp g pub s)

def shadow (T : Blocks) (s : Ks) (x : Obs) : O :=
  marked k (restrict k T s) x

theorem shadow_eq (T : Blocks) (s : Ks) (x : Obs) :
    shadow k T s x = NativeAux.combine k (unopened k T) (marked k s x) (save x) := by
  simp only [shadow,marked,NativeAux.combine,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · ext i j
    cases hj : unopened k T j <;> simp [Splice.select,stamp_mask,hj]
  funext j
  cases hj : unopened k T j <;> simp [Splice.select,stamp_body,hj]

end

/-! ## The next choice depends only on controls that have already been read -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "Blocks" => Finset (Fin (dimension k))

open Affine.Digits
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (at_public Index)
local notation "read" => unpack (native k) (publicSamples k)

local notation "pkey" => Blocks × Blocks
local notation "offer" => ViewObserver k

local notation "raw" => Tangent.Twin.fixed (fresh k) (count k)
local notation "history" => O → Blocks
local notation "choice" => O → pkey
/-- The two sets are the indices read before and after one step. -/
def Stable (f : choice) :=
  ∀ X Y : Obs, f (NativeAux.combine k (unopened k (f (save X)).1) (save X) (save Y)) = f (save X)

def states (p q : history) (x : O) : pkey := (p x,q x)

theorem restore_prefix (h : Fin M → Bool) (X Y : Obs) :
    NativeAux.combine k h (NativeAux.combine k h (save X) (save Y)) (save X) = save X := by
  simp only [NativeAux.combine,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · ext i j
    cases hj : h j <;> simp [Splice.select,hj]
  funext j
  cases hj : h j <;> simp [Splice.select,hj]

theorem overwrite (h : Fin M → Bool) (X Y : Obs) (z : O) :
    NativeAux.combine k h (NativeAux.combine k h (save X) (save Y)) z =
      NativeAux.combine k h (save X) z := by
  simp only [NativeAux.combine,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · ext i j
    cases hj : h j <;> simp [Splice.select,hj]
  funext j
  cases hj : h j <;> simp [Splice.select,hj]

theorem stable_iff (f : choice) (hf : Stable k f) (v : pkey) (X Y : Obs) :
    f (NativeAux.combine k (unopened k v.1) (save X) (save Y)) = v ↔ f (save X) = v := by
  constructor
  · intro h
    let Z := Affine.Digits.Splice.select k (unopened k v.1) Y X
    have he : save Z = NativeAux.combine k (unopened k v.1) (save X) (save Y) := by
      simp only [NativeAux.combine,unpack,readView_storeTranscript,Z]
    have hm := hf Z X
    rw [he,h,restore_prefix] at hm
    exact hm
  rintro rfl
  exact hf X Y

theorem shadow_stable (f : choice) (hf : Stable k f) (s : Ks) (X : Obs) :
    f (shadow k (f (marked k s X)).1 s X) = f (marked k s X) := by
  rw [shadow_eq]
  exact hf _ _

theorem shadow_rest (T : Blocks) (s : Ks) (X : Obs) (d : offer) :
    combined k (unopened k T) d (shadow k T s X) =
      combined k (unopened k T) d (marked k s X) := by
  funext z
  rw [shadow_eq,combined,combined]
  exact congrArg d (overwrite k _ _ _ _)

def gate {I : Type} [DecidableEq I] (p : O → I) (i : I) (d : offer) : offer :=
  fun x ↦ if p x = i then d x else pure false

theorem gate_score {I : Type} [DecidableEq I] (p : O → I) (i : I) (d : offer) (x : O) :
    Pr[= true | gate k p i d x].toReal = if p x = i then Pr[= true | d x].toReal else 0 := by
  by_cases h : p x = i <;> simp [gate,h]

theorem sum_mean {I X : Type} [Fintype I] [Fintype X] (μ : ProbComp X) (F : I → X → ℝ) :
    ∑ i, expectation μ (F i) = expectation μ (fun x ↦ ∑ i, F i x) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem marked_score (d : offer) (s t : Ks) :
    observe k d s t =
      expectation (raw s) (fun X ↦ Pr[= true | d (marked k t X)].toReal) := by
  rw [as_message]
  simp only [Extrapolate.score,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,expectation_pure,marked]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
