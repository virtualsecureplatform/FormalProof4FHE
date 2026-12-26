import FormalProof4FHE.LWE.GSWOneCircularNativePivotNoise

/-! # Polynomial conversion to and from the normalized key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePivot
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativePatch (patch put)
open NativeOrientation (pivot select)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## One control bit per output word in either direction -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "W" => width k

local notation "Pos" => Fin (dimension k)
local notation "pin" => NativeOrientation.pivot k

open NativeOrientation (mux pairSignals prepend)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "cells" => Index N M W

def choose (back : Bool) (z : Ks) : Ks := if back then z else fun _ ↦ false

def extra (A : Cells) (back : Bool) (z : Ks) : Obs :=
  if back then -shift k A z else shift k A z

def program (A : Cells) (back : Bool) (z : Ks) (X : Obs) :=
  place k A (choose k back z) X + extra k A back z

theorem program_read (A : Cells) (X : Obs) :
    program k A false (select k X) X = normal k A X := by
  have he : shift k A (select k X) = shift k A (flags k A X.1) := by
    apply patch_same
    intro i hi
    simp [flags,NativeOrientation.select,low,hi]
  simp only [program,extra,Bool.false_eq_true,ite_false,he]
  rfl

theorem program_back (A : Cells) (X : Obs) :
    program k A true (flags k A X.1) (normal k A X) = X := by
  simp only [program,choose,extra,ite_true,place_normal,add_neg_cancel_right]

theorem apply_eq (A : Cells) (back : Bool) (z : Ks) (X : Obs) (i : Pos) (c : Col) :
    (program k A back z X).1 i c =
      (if i ∈ A ∧ c = pin i then write k (X.1 i c) (choose k back z i) else X.1 i c) +
      if back then -put k A (binaryEmbed z) c i else put k A (binaryEmbed z) c i := by
  cases back <;> rfl

theorem other_mask (A : Cells) (z y : Ks) (X : Obs) (back : Bool)
    (i : Pos) (c : Col) (hc : i ∉ A ∨ c ≠ pin i ∨ z i = y i)
    (he : put k A (binaryEmbed z) c = put k A (binaryEmbed y) c) :
    (program k A back z X).1 i c = (program k A back y X).1 i c := by
  rw [apply_eq,apply_eq,he]
  split
  next h =>
    have ht := (hc.resolve_left (not_not.mpr h.1)).resolve_left (not_not.mpr h.2)
    cases back <;> simp [choose,ht]
  · rfl

theorem by_mask (A : Cells) (i : Pos) (c : Col) :
    ∃ j : Pos, ∀ z y : Ks, z j = y j → ∀ X back,
      (program k A back z X).1 i c = (program k A back y X).1 i c := by
  by_cases hp : c = pin i
  · subst c
    refine ⟨i,fun z y h X b ↦ other_mask k A z y X b i _ (Or.inr (Or.inr h)) ?_⟩
    let l : lvl := ⟨0,by simp [native,scale]⟩
    change put k A (binaryEmbed z) (levelRow k (i,i.succ) l) =
      put k A (binaryEmbed y) (levelRow k (i,i.succ) l)
    simp [NativePatch.mask_slot]
  have hh : ∃ j : Pos, ∀ z y : Ks, z j = y j →
      put k A (binaryEmbed z) c = put k A (binaryEmbed y) c := by
    apply NativePad.columns k (P := fun u ↦ ∃ j : Pos, ∀ z y : Ks, z j = y j →
      put k A (binaryEmbed z) u = put k A (binaryEmbed y) u) _ _ c
    · intro u
      exact ⟨i,fun _ _ _ ↦ by simp [NativePatch.public_slot]⟩
    intro j u l
    refine ⟨j,?_⟩
    intro z y h
    cases u using Fin.cases with
    | zero => simp [NativePatch.body_slot]
    | succ r => simp only [NativePatch.mask_slot,binaryEmbed,h]
  obtain ⟨j,hj⟩ := hh
  exact ⟨j,fun z y h X b ↦ other_mask k A z y X b i _ (Or.inr (Or.inl hp)) (hj z y h)⟩

theorem by_bit (A : Cells) (j : cells) :
    ∃ i : Pos, ∀ z X b, bit j (program k A b z X) =
      bit j (program k A b (fun _ ↦ z i) X) := by
  rcases j with ⟨_|r,c,l⟩
  · have hn : 0 < N := by rw [dim_formula]; positivity
    refine ⟨⟨0,hn⟩,?_⟩
    intro z X b
    cases b <;> rfl
  obtain ⟨i,hi⟩ := by_mask k A r c
  refine ⟨i,fun z X b ↦ ?_⟩
  simp only [bit,hi z (fun _ ↦ z i) rfl X b]

end

/-! ## Polynomial circuits for both representations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Cells" => Finset (Fin (dimension k))
local notation "W" => width k
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "O" => StoredParity.Circuit.View k

open NativeOrientation (mux pairSignals prepend)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "cells" => Index N M W

local notation "price" => Polynomial.eval k (queryPoly 0)

theorem fixed_gate (A : Cells) (back b : Bool) (j : cells) :
    Builds S {fun X ↦ bit j (program k A back (fun _ ↦ b) (loadView X))} (price) := by
  let z : Ks := fun _ ↦ b
  have h₁ : Builds S {NativeShift.entry k j} ((0 : Polynomial ℕ).eval k) := by
    rw [Polynomial.eval_zero]
    exact single ⟨_,⟨j,rfl⟩,rfl⟩
  have h₂ := (NativeHints.read_gates k 0 _ h₁ (extra k A back z)).subst loadView
  rw [show pull loadView {NativeHints.read k (NativeShift.entry k j) (extra k A back z)} =
    {NativeHints.read k (NativeShift.entry k j) (extra k A back z) ∘ loadView}
      from Set.image_singleton] at h₂
  have h₃ := h₂.subst (fun Y ↦ save (place k A (choose k back z) (loadView Y)))
  have h := (place_size k A (choose k back z)).series h₃
  rw [zero_add] at h
  simp only [pull,Set.image_singleton,Function.comp_def,NativeHints.read,NativeShift.entry,
    unpack,readView_storeTranscript] at h
  exact h

theorem choose_gate (A : Cells) (back : Bool) {L : Type} {T : Signals L} {Y : L → O} (hY : pull Y S ⊆ T)
    (c : L → Ks) (hc : ∀ i, (fun x ↦ c x i) ∈ T) (j : cells) :
    Builds T {fun x ↦ bit j (program k A back (c x) (loadView (Y x)))} (price + price + 3) := by
  obtain ⟨i,hi⟩ := by_bit k A j
  have hd (b : Bool) : Builds T {fun x ↦ bit j (program k A back (fun _ ↦ b)
      (loadView (Y x)))} (price) := by
    have he := (fixed_gate k A back b j).subst Y
    unfold pull at he
    rw [Set.image_singleton] at he
    exact NativeShift.widen he hY
  convert mux (hc i) (hd true) (hd false) using 1
  congr 1
  funext x
  rw [hi (c x) _ back]
  cases c x i <;> simp

noncomputable def charge :=
  (size+1) * rowPolynomial * (Polynomial.X+1)^2 *
    (queryPoly 0 + queryPoly 0 + 3)

theorem charge_eval : charge.eval k = (N+1)*M*W*(price + price + 3) := by
  simp only [charge,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem dynamic (A : Cells) (back : Bool) {L : Type} {T : Signals L} {Y : L → O} (hY : pull Y S ⊆ T)
    (c : L → Ks) (hc : ∀ i, (fun x ↦ c x i) ∈ T) :
    Builds T (pull (fun x ↦ save (program k A back (c x) (loadView (Y x)))) S) (charge.eval k) := by
  let G := fun x ↦ save (program k A back (c x) (loadView (Y x)))
  have he : pull G S = Set.range (fun j : cells ↦ fun x ↦
      bit j (program k A back (c x) (loadView (Y x)))) := by
    unfold StoredParity.Circuit.wires stored pull batch G
    rw [Set.image_image,← Set.range_comp]
    simp only [Function.comp_def,readView_storeTranscript]
  change Builds T (pull G S) _
  rw [he,charge_eval]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_assoc] using
    bank _ (choose_gate k A back hY c hc)

end

/-! ## Circuits for the joint view and for fixed disclosed bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Cells" => Finset (Fin (dimension k))
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "O" => StoredParity.Circuit.View k

local notation "Pos" => Fin (dimension k)

open NativeOrientation (mux pairSignals prepend)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "Joint" => StoredParity.Circuit.View k × Bits (dimension k)

local notation "PairTest" => StoredParity.Circuit.View k × Bits (dimension k) → ProbComp Bool

def prepare (A : Cells) (Y : O) : Joint :=
  (save (normal k A (loadView Y)),flags k A (loadView Y).1)

def finish (A : Cells) (Y : Joint) : O := save (program k A true Y.2 (loadView Y.1))

theorem roundtrip (A : Cells) (X : Obs) : finish k A (prepare k A (save X)) = save X := by
  simp only [finish,prepare,unpack,readView_storeTranscript,program_back]

theorem forward (A : Cells) :
    Builds S (pull (fun X ↦ (prepare k A X).1) S) (charge.eval k) := by
  have hh := dynamic k A false (T := S) (Y := id) (by rintro _ ⟨_,hf,rfl⟩; exact hf)
    (fun X ↦ select k (loadView X)) (NativeOrientation.select_wire k)
  simp only [id_eq,program_read] at hh
  exact hh

theorem prepare_size (A : Cells) :
    Builds S (pull (prepare k A) (pairSignals k)) (charge.eval k) := by
  have h₂ : Builds S (Set.range (fun i : Pos ↦ fun X : O ↦ flags k A (loadView X).1 i)) 0 := by
    suffices hh : ∀ i : Pos, Builds S {fun X : O ↦ flags k A (loadView X).1 i} 0 by
      simpa only [mul_zero] using bank _ hh
    intro i
    by_cases hi : i ∈ A
    · simp only [flags,hi,ite_true]
      exact single (NativeOrientation.select_wire k i)
    · simp only [flags,hi,ite_false]
      exact Builds.constant _ _
  have he := Builds.parallel (forward k A) h₂
  rw [add_zero] at he
  unfold pairSignals pull
  rw [Set.image_union,Set.image_image,← Set.range_comp]
  exact he

theorem finish_size (A : Cells) :
    Builds (pairSignals k) (pull (finish k A) S) (charge.eval k) :=
  dynamic k A true (Y := Prod.fst) Set.subset_union_left Prod.snd (fun i ↦ Or.inr ⟨i,rfl⟩)

theorem read_size (A : Cells) {d : offer} {r : ℕ} (hd : Mixture S d r) :
    Mixture S (read k A d) (charge.eval k + r) := prepend hd (forward k A)

def restrict (A : Cells) (w : Ks) : Ks := fun i ↦ if i ∈ A then w i else false

def atBits (A : Cells) (F : PairTest) (w : Ks) : offer := fun Y ↦ F (Y, restrict k A w)

theorem atBits_size (A : Cells) {F : PairTest} {r : ℕ}
    (hF : Mixture (pairSignals k) F r) (w : Ks) :
    Mixture S (atBits k A F w) r := by
  let G := fun Y : O ↦ (Y,restrict k A w)
  have h₁ : Builds S (pull id S) 0 := by
    apply Builds.wires
    rintro _ ⟨_,hf,rfl⟩
    exact hf
  have h₂ : Builds S (Set.range (fun i : Pos ↦ fun _ : O ↦ restrict k A w i)) 0 := by
    simpa only [mul_zero] using bank (fun i : Pos ↦ fun _ : O ↦ restrict k A w i)
      (fun _ ↦ Builds.constant S _)
  have hg : Builds S (pull G (pairSignals k)) 0 := by
    unfold pairSignals pull
    rw [Set.image_union,Set.image_image,← Set.range_comp]
    exact Builds.parallel h₁ h₂
  have h := prepend hF hg
  rw [zero_add] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePivot
