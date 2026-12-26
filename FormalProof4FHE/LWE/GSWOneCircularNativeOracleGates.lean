import FormalProof4FHE.LWE.GSWOneCircularNativeOracleReplay

/-! # A polynomial circuit for replaying a control request -/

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
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "Blocks" => Finset (Fin (dimension k))

open Affine.Digits
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (at_public)
local notation "read" => unpack (native k) (publicSamples k)

local notation "offer" => ViewObserver k

local notation "raw" => Tangent.Twin.fixed (fresh k) (count k)
local notation "history" => O → Blocks

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "loc" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Index (dimension k) (count k) (width k)

def Computable (p : history) (b : ℕ) :=
  ∀ j, Builds S {fun x ↦ unopened k (p x) j} b

theorem vacant_size (b : ℕ) : Computable k (fun _ ↦ ∅) b :=
  fun j ↦ (Builds.constant S (unopened k ∅ j)).budget (Nat.zero_le b)

theorem select_bit (h : Fin M → Bool) (A B : Obs) (i : loc) :
    bit i (Splice.select k h A B) = if h i.2.1 then bit i A else bit i B := by
  rcases i with ⟨_|a,j,u⟩ <;> cases hj : h j <;> simp [bit,Splice.select,hj]

theorem stamp_bit (T : Blocks) (s : Ks) (Z : Obs) (i : loc) :
    bit i (Z + stamp g pub (restrict k T s)) =
      if unopened k T i.2.1 then bit i Z else bit i (Z + stamp g pub s) := by
  rcases i with ⟨_|a,j,u⟩ <;> cases hj : unopened k T j <;>
    simp [bit,stamp_mask,stamp_body,hj]

def circuitInput (p q : history) (s : Ks) (Z : Obs) (x : O) : Obs :=
  Splice.select k (unopened k (p x)) (Z + stamp g pub (restrict k (q x) s)) (read x)

theorem input_bit (p q : history) (s : Ks) (Z : Obs) (x : O) (i : loc) :
    bit i (circuitInput k p q s Z x) =
      if unopened k (p x) i.2.1 then
        (if unopened k (q x) i.2.1 then bit i Z else bit i (Z + stamp g pub s))
      else bit i (read x) := by
  rw [circuitInput,select_bit,stamp_bit]

theorem mux_size {b : ℕ} {p q z : O → Bool} (u v : Bool)
    (hp : Builds S {p} b) (hq : Builds S {q} b) (hz : Builds S {z} 0) :
    Builds S {fun x ↦ if p x then (if q x then u else v) else z x} (3*b+3) := by
  let w := fun x : Bool ↦ if x then u else v
  have ha := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hp hq
    (fun i j ↦ i && w j)
  have hb := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hp hz
    (fun i j ↦ !i && j)
  have hc := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine ha hb (· || ·)
  have he : (fun x ↦ if p x then (if q x then u else v) else z x) =
      fun x ↦ (p x && w (q x)) || (!p x && z x) := by
    funext x
    cases p x <;> simp [w]
  rw [he]
  exact hc.budget (by omega)

theorem per_wire {p q : history} {b : ℕ} (hp : Computable k p b) (hq : Computable k q b)
    (s : Ks) (Z : Obs) (i : loc) :
    Builds S {fun x ↦ bit i (circuitInput k p q s Z x)} (3*b+3) := by
  simp_rw [input_bit]
  apply mux_size k _ _ (hp _) (hq _)
  exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single ⟨_,⟨i,rfl⟩,rfl⟩

noncomputable def cost (B : Polynomial ℕ) :=
  (size+1)*rowPolynomial*(Polynomial.X + 1)^2*(3*B+3)

theorem cost_eq (B : Polynomial ℕ) : (cost B).eval k =
    Fintype.card (loc) * (3*B.eval k + 3) := by
  simp only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval,
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Index,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,mul_assoc]
  rfl

theorem prepare_size {p q : history} {B : Polynomial ℕ} (hp : Computable k p (B.eval k))
    (hq : Computable k q (B.eval k)) (s : Ks) (Z : Obs) :
    Builds S (pull (fun x ↦ save (circuitInput k p q s Z x)) S) ((cost B).eval k) := by
  rw [cost_eq]
  have he : pull (fun x ↦ save (circuitInput k p q s Z x)) S =
      Set.range (fun i : loc ↦ fun x ↦ bit i (circuitInput k p q s Z x)) := by
    unfold StoredParity.Circuit.wires stored pull batch
    rw [Set.image_image,← Set.range_comp]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  exact bank _ (per_wire k hp hq s Z)

def answer (p q : history) (d : offer) (s : Ks) : offer :=
  fun x ↦ second k (combined k (unopened k (p x)) d) s (restrict k (q x) s) x

theorem answer_size {p q : history} {P B : Polynomial ℕ} {d : offer}
    (hp : Computable k p (B.eval k)) (hq : Computable k q (B.eval k)) (hd : Mixture S d (P.eval k))
    (s : Ks) : Mixture S (answer k p q d s) ((cost B + P).eval k) := by
  have he : answer k p q d s = fun x ↦ raw s >>= fun Z ↦ d (save (circuitInput k p q s Z x)) := by
    funext x
    simp only [answer,NativeAux.second,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,
      bind_assoc,LawfulMonad.pure_bind,combined,NativeAux.combine,unpack,readView_storeTranscript,circuitInput]
  rw [he,Polynomial.eval_add]
  exact IntervalCover.Circuit.randomized (raw s) _ d (prepare_size k hp hq s) hd

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
