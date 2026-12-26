import FormalProof4FHE.LWE.GSWOneCircularNativeRoundsSecurity

/-! # Reading every column incident to a new block of indices -/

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
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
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

/-- Only high levels of off-diagonal products with both endpoints in T. -/
def keep (T : Blocks) (j : Fin M) : Bool :=
  match address k j with
  | none => false
  | some z => decide (relevant k T z)

theorem keep_inter (T U : Blocks) (j : Fin M) :
    keep k (T ∩ U) j = (keep k T j && keep k U j) := by
  unfold keep
  cases address k j with
  | none => rfl
  | some z =>
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,relevant,Finset.mem_inter]
    tauto

theorem omitted_upper (T : Blocks) (s : Ks) (j : Fin M) (hj : keep k T j = false) :
    upperPart k T s j = 0 := by
  have hc := congrFun (cancel_upper k T s) j
  unfold expose at hc
  unfold keep at hj
  cases h : address k j with
  | none => simpa only [h,Pi.zero_apply] using hc
  | some z =>
    have he : ¬relevant k T z := by simpa only [h,decide_eq_false_iff_not] using hj
    simpa only [h,ite_eq_right he,Pi.zero_apply] using hc

theorem retained_pair (T : Blocks) (s : Ks) (i j : Fin N) (d : Fin Wg)
    (h : keep k T (levelRow k (i,j.succ) d) = true) :
    body k T s (levelRow k (i,j.succ) d) = 0 ∧
      Q s (levelRow k (i,j.succ) d) = upperPart k T s (levelRow k (i,j.succ) d) := by
  simp only [keep,address_pair,decide_eq_true_eq,relevant] at h
  obtain ⟨hi,hj,hne,hd⟩ := h
  refine ⟨level_zero k T s _ d (by simp [internal,hi,hj,hne]),?_⟩
  rw [upper_pair k T s i j d hi hj hne,← signal_product,at_level]
  cases hs : s i <;> cases ht : s j <;>
    simp [Worst.PublicRelation.Lifted.product,Worst.PublicRelation.Lifted.factor,hs,ht,hd]

theorem retained (T : Blocks) (s : Ks) (c : Fin M) (hc : keep k T c = true) :
    body k T s c = 0 ∧ Q s c = upperPart k T s c := by
  revert hc
  unfold count errorCount at c
  refine Fin.addCases (fun a ↦ ?_) (fun u ↦ ?_) c
  · intro ha
    have hh : keep k T (row a) = false := by rw [keep,address_public]
    exact (Bool.false_ne_true (hh.symm.trans ha)).elim
  have ha (i : Fin N) (j : Fin (N+1)) (d : Fin Wg) :
      keep k T (levelRow k (i,j) d) = true →
        body k T s (levelRow k (i,j) d) = 0 ∧
        Q s (levelRow k (i,j) d) = upperPart k T s (levelRow k (i,j) d) := by
    cases j using Fin.cases with
    | zero => simp [keep,address_body]
    | succ j => exact retained_pair k T s i j d
  let a := selfKeyPosition N Wg u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hz := ha a.1 a.2.1 a.2.2
  rw [levelRow,he] at hz
  exact hz

theorem retained_mix (T : Blocks) (s : Ks) :
    NativeAux.mix k (keep k T) (Q s) (body k T s) = body k T s + upperPart k T s := by
  funext j
  cases hj : keep k T j
  · simp [NativeAux.mix,hj,omitted_upper k T s j hj]
  obtain ⟨hu,hv⟩ := retained k T s j hj
  simp [NativeAux.mix,hj,hu,hv]

def openBlock (D : Blocks) : Stage k where
  later := keep k Dᶜ
  labels := Label k Dᶜ
  finite := inferInstance
  tag := record k Dᶜ
  coeff := fun l ↦ (gadgetBlock k * linear k Dᶜ l).transpose
  offset := fun _ ↦ 0

theorem open_price (D : Blocks) : charge k (openBlock k D) = 2^D.card := by
  change Fintype.card (Label k Dᶜ) = _
  simp [Label]

theorem open_valid (D : Blocks) (d : ViewObserver k) : Valid k (openBlock k D) d := by
  have he (s : Ks) : phase k (openBlock k D) s = body k Dᶜ s := by
    simp only [phase,openBlock,add_zero,vecMul_transpose,body,proxy,mulVec_mulVec]
  intro s
  rw [he,show (openBlock k D).later = keep k Dᶜ from rfl,retained_mix]
  exact erase_lower k d Dᶜ s

/-! ## Only the products still present in the remaining columns cost labels -/

section

open Affine.Digits
local notation "read" => unpack (native k) (publicSamples k)
def Restricted (T : Blocks) (d : ViewObserver k) :=
  ∀ (A : Mask) (b v : Y), (∀ j, keep k T j = true → b j = v j) →
    NativeHints.response k d A b = NativeHints.response k d A v

theorem rest_response (D : Blocks) (d : ViewObserver k) (y : O) (A : Mask) (b : Y) :
    NativeHints.response k (rest k (openBlock k D) d y) A b =
      NativeHints.response k d (mixedMask k (keep k Dᶜ) A (read y).1)
        (NativeAux.mix k (keep k Dᶜ) b (read y).2) := by
  simp only [NativeHints.response,rest,combined,NativeAux.combine,unpack,readView_storeTranscript]
  rfl

theorem first_block (D : Blocks) (d : ViewObserver k) (y : O) :
    Restricted k Dᶜ (rest k (openBlock k D) d y) := by
  intro A b v h
  rw [rest_response,rest_response]
  apply congrArg (NativeHints.response k d _)
  funext j
  cases hj : keep k Dᶜ j
  · simp [NativeAux.mix,hj]
  simp [NativeAux.mix,hj,h j hj]

theorem next_block (T D : Blocks) (d : ViewObserver k) (hd : Restricted k T d) (y : O) :
    Restricted k (T \ D) (rest k (openBlock k D) d y) := by
  intro A b v h
  rw [rest_response,rest_response]
  apply hd
  intro j hj
  cases ht : keep k Dᶜ j
  · simp [NativeAux.mix,ht]
  have hz : keep k (T \ D) j = true := by
    rw [sdiff_eq]
    change keep k (T ∩ Dᶜ) j = true
    simp only [keep_inter,hj,ht,Bool.and_self]
  simp [NativeAux.mix,ht,h j hz]

theorem discard_body (T : Blocks) (d : ViewObserver k) (hd : Restricted k T d)
    (s : Ks) (v : Y) :
    observeBody k d s (body k T s + v) = observeBody k d s v := by
  have hc : effect k d (body k T s) = effect k d 0 := by
    funext A b
    apply hd
    intro j hj
    simp only [Pi.add_apply,(retained k T s j hj).1,Pi.zero_apply]
  rw [add_comm,effect_congr k d s _ _ _ hc,add_zero]

theorem last_block (T : Blocks) (d : ViewObserver k) (hd : Restricted k T d)
    {b : ℕ} (hb : Described k T d b) : Leaf k (2^b) d := by
  obtain ⟨L,inst,hc,a,A,v,h⟩ := hb
  refine ⟨L,inst,hc,a,A,v,?_⟩
  intro s
  have hm := erase_lower k d T s
  rw [effect_congr k d s _ _ _ (h s),discard_body k T d hd] at hm
  exact hm

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
