import FormalProof4FHE.LWE.GSWOneCircularSparseBlankTransfer

/-! # One secret position per block in the original GSW controls -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BlockChoice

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


open GSWBinaryRandomization (transformTranscript)
open IntervalCover.Circuit.Gates.Decode (unpack)
open HiddenPositions (Choices reachNear Enough)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst (loss inverse_flip)

open SparseFlip (indicator flipped shift shift_gates randomize random_gates real_bound)
open HiddenPositions (key risk)
open ProjectionTest (label)

open FreshSphere (order)
open HiddenPositions (advice reachFar)
open SparseBlank (Applies Admissible Secure gap)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow signal_product product factor at_level at_public)

/-! ## Choosing one secret position independently in each block -/

section

variable {r b n : ℕ} (e : Fin r × Fin b ↪ Fin n)

abbrev Draw (r b : ℕ) := Fin r → Fin b

def support (x : Draw r b) : Finset (Fin n) :=
  Finset.univ.image (fun i ↦ e (i,x i))

theorem mem (x : Draw r b) (i : Fin r) (a : Fin b) :
    e (i,a) ∈ support e x ↔ x i = a := by
  simp [support,e.injective.eq_iff]

theorem size (x : Draw r b) : (support e x).card = r := by
  rw [support,Finset.card_image_of_injective _ (by
    intro i j h
    exact congrArg Prod.fst (e.injective h)),Finset.card_univ,Fintype.card_fin]

theorem injective : Function.Injective (support e) := by
  intro x y h
  funext i
  rw [← mem e x,h,mem]

theorem volume : Fintype.card (Draw r b) = b^r := by
  unfold Draw
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def secret (x : Draw r b) := indicator (support e x)

theorem inside (x : Draw r b) (i : Fin r) (a : Fin b) :
    secret e x (e (i,a)) = decide (x i = a) := by
  simp only [secret,indicator,mem]

theorem outside (x : Draw r b) (i : Fin n) (h : i ∉ Set.range e) :
    secret e x i = false := by
  have hu : i ∉ support e x := by
    intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact h ⟨(j,x j),hj⟩
  simp [secret,indicator,hu]

def place (h : r*b ≤ n) : Fin r × Fin b ↪ Fin n :=
  ⟨fun p ↦ Fin.castLE h (finProdFinEquiv p),
    (Fin.castLE_injective h).comp finProdFinEquiv.injective⟩

variable (k : ℕ)

theorem test (f : Fin r × Fin b ↪ Fin (dimension k))
    (h : Enough k (twoWidths (atRoot k)) r (b^r) 1) :
    Applies k (Draw r b) r (support f) := by
  exact ⟨fun x ↦ (size f x).le,injective f,by rwa [volume]⟩

end

/-! ## The public rows, controls and quadratic terms in block coordinates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

open GSWQuadraticPreimageGSW
variable {r b : ℕ} (e : Fin r × Fin b ↪ Fin (dimension k)) (x : Draw r b)

theorem public_row (j : Fin Pub) :
    sig (secret e x) (publicColumn (native k) (n := N) (p := Pub) j) = 0 := by
  rw [← signal_product,at_public]

theorem direct (i : Fin r) (a : Fin b) (d : Dig) :
    sig (secret e x) (levelRow k (e (i,a),0) d) =
      if x i = a then (2:Q)^d.val else 0 := by
  rw [← signal_product,at_level]
  simp [product,StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.factor,
    inside,mul_ite]

theorem pair (i j : Fin r) (a c : Fin b) (d : Dig) :
    sig (secret e x) (levelRow k (e (i,a),(e (j,c)).succ) d) =
      if x i = a ∧ x j = c then -((2:Q)^d.val) else 0 := by
  rw [← signal_product,at_level]
  simp [product,StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.factor,
    inside,mul_ite]

theorem same (i : Fin r) (a c : Fin b) (d : Dig) (h : a ≠ c) :
    sig (secret e x) (levelRow k (e (i,a),(e (i,c)).succ) d) = 0 := by
  rw [pair,ite_eq_right (fun hh ↦ h (hh.1.symm.trans hh.2))]

theorem unused (i j : Pos) (d : Dig) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    sig (secret e x) (levelRow k (i,j.succ) d) = 0 := by
  rw [← signal_product,at_level]
  rcases h with hi|hj
  · simp [product,StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.factor,
      outside e x i hi]
  · simp [product,StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.factor,
      outside e x j hj]

theorem masks (A : Mask) (c : Cols) :
    (binaryEmbed (secret e x) ᵥ* A) c = ∑ i, A (e (i,x i)) c := by
  change (∑ i, binaryEmbed (secret e x) i * A i c) = _
  have h : Function.Injective (fun i ↦ e (i,x i)) := by
    intro i j h
    exact congrArg Prod.fst (e.injective h)
  have he (i : Pos) : binaryEmbed (secret e x) i * A i c =
      if i ∈ support e x then A i c else 0 := by
    by_cases hi : i ∈ support e x <;> simp [binaryEmbed,secret,indicator,hi]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,support,
    Finset.sum_image h.injOn]

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockChoice
