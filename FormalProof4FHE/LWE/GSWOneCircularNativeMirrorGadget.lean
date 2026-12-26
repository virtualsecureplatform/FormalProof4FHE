import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorTranslation

/-! # A hidden change to one mask coordinate of one GSW control -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open NativeClique (addPair outcome)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## Oriented mask increments in the original GSW layout -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Pair" => Fin (dimension k) × Fin (dimension k)

local notation "fullVec" => binaryEmbed («R» := ZMod (modulus k)) (fun _ : Fin (dimension k) ↦ true)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev PairAt (i : ℕ) := Fin (dimension i) × Fin (dimension i)

def direction (p : Pair) : Body := fun c ↦
  match gshape c with
  | .quadratic i j => if p.1 ≠ p.2 ∧ i = p.1 ∧ j = p.2 then -(gwt c) else 0
  | _ => 0

def control (p : Pair) : Raw := (NativeFixedBody.patch k p.2 (direction k p),0)

theorem control_mask (p : Pair) : fullVec ᵥ* (control k p).1 = direction k p :=
  NativeFixedBody.inserted k p.2 _ rfl _

theorem direction_public (p : Pair) (i : Fin pub) :
    direction k p (row i) = 0 := by
  simp [direction,publicColumn,shape,GSWMixedRandomization.jointShape]

theorem direction_linear (p : Pair) (i : Pos) (d : Fin Wg) :
    direction k p (levelRow k (i,0) d) = 0 := by
  simp [direction,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,selfKeyPosition_selfKeyColumn]

theorem direction_product (p : Pair) (i j : Pos) (d : Fin Wg) :
    direction k p (levelRow k (i,j.succ) d) =
      if p.1 ≠ p.2 ∧ i = p.1 ∧ j = p.2 then (2:R)^d.val else 0 := by
  simp [direction,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,selfKeyPosition_selfKeyColumn,
    GSWMixedStoredView.weight,GSWMixedRandomization.jointWeight,
    GSWBinaryRandomization.selfKeyWeight,TFHE.Gadget.Base.gadget]
  rfl

theorem entry (p : Pair) (i j u : Pos) (d : Fin Wg) :
    (control k p).1 u (levelRow k (i,j.succ) d) =
      if u = p.2 ∧ p.1 ≠ p.2 ∧ i = p.1 ∧ j = p.2 then (2:R)^d.val else 0 := by
  change (Pi.single p.2 (direction k p (levelRow k (i,j.succ) d)) : Pos → R) u = _
  by_cases hu : u = p.2
  · subst u
    rw [Pi.single_eq_same,direction_product]
    simp only [true_and]
  rw [Pi.single_eq_of_ne hu,ite_eq_right (by simp [hu])]

theorem unordered (i j a b : Pos) :
    (min i j,max i j) = (min a b,max a b) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [min_def,max_def,Prod.mk.injEq]
  split_ifs <;> omega

theorem decompose (p : Pair) : addPair k p = direction k p + direction k p.swap := by
  funext c
  rw [Pi.add_apply]
  apply NativeOracle.columns k _ _ _ c
  · intro i
    rw [NativeClique.public_eq,direction_public,direction_public,add_zero]
  rintro ⟨i,x⟩ d
  cases x using Fin.cases with
  | zero => rw [NativeClique.direct,direction_linear,direction_linear,add_zero]
  | succ j =>
    rw [NativeClique.product,direction_product,direction_product]
    simp only [Prod.fst_swap,Prod.snd_swap,unordered]
    split_ifs <;> grind

end

/-! ## Security for a hidden change in one coordinate of one control -/

section

variable (k : ℕ)

variable (T : Finset (Fin (dimension k)))

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

attribute [local instance] NativeFlip.dim_ne

theorem orientation (p : ∀ i, PairAt i) (h : Stable (fun i ↦ control i (p i))) :
    Stable (fun i ↦ (0,direction i (p i))) := by
  have ht := stable_neg _ (stable_body (fun i ↦ (control i (p i)).1) h)
  simpa only [Prod.neg_mk,neg_zero,neg_neg,control_mask] using ht

theorem pair (p : ∀ i, PairAt i)
    (h : ∀ r : ∀ i, PairAt i, Stable (fun i ↦ control i (r i))) :
    Stable (fun i ↦ (0,addPair i (p i))) := by
  have ht := stable_add _ _ (orientation p (h p))
    (orientation (fun i ↦ (p i).swap) (h _))
  simpa only [Prod.mk_add_mk,zero_add,decompose] using ht

theorem of_controls (hl : Hard dimension)
    (h : ∀ p : ∀ i, PairAt i, Stable (fun i ↦ control i (p i))) : Circular := by
  have ht := hide (I := PairAt) (fun i p ↦ (0,addPair i p)) (fun p ↦ pair p h)
  apply NativeClique.of_hidden hl
  intro P f hf
  simp_rw [NativeClique.hidden_eq]
  exact ht P f hf

theorem circular_iff_control (hl : Hard dimension) :
    Circular ↔ Hidden (I := PairAt) control := by
  refine ⟨fun hc ↦ hide _ (fun _ ↦ stable_of_circular hl hc _),
    fun h ↦ of_controls hl (reveal _ (size^2) ?_ h)⟩
  intro i
  simp [PairAt,size_eq,sq]

theorem circular_iff_gadget (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal |score (perturb (I := PairAt) i control) (f i) -
        score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) (f i)|) :=
  circular_iff_control hl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
