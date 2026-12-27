import FormalProof4FHE.LWE.GSWOneCircularMarkMatchingSecurity

/-! # Exact fresh GSW signals with protected pair columns -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMarks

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

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

/-! ## Protecting a graph of fresh GSW pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)

def keep (G : Graph) (c : Cols) : Prop :=
  ∃ (i j : Pos) (h : i ≠ j) (u : Dig),
    c = levelRow k (i,j.succ) u ∧ Triangle.slot i j h ∈ G

noncomputable def change (G : Graph) (s : Ks) (U : set) : Y := fun c ↦
  if keep k G c then 0 else shift k s U c

theorem fixed_public (G : Graph) (s : Ks) (U : set) (i : Fin Pub) :
    change k G s U (publicColumn (native k) (n := N) (p := Pub) i) = 0 := by
  unfold change
  rw [SparseClique.fixed_public,ite_self]

theorem fixed_body (G : Graph) (s : Ks) (U : set) (i : Pos) (u : Dig) :
    change k G s U (levelRow k (i,0) u) = 0 := by
  unfold change
  rw [SparseClique.fixed_first,ite_self]

theorem fixed_diag (G : Graph) (s : Ks) (U : set) (i : Pos) (u : Dig) :
    change k G s U (levelRow k (i,i.succ) u) = 0 := by
  simp [change,SparseClique.pair]

theorem keep_pair (G : Graph) (i j : Pos) (h : i ≠ j) (u : Dig) :
    keep k G (levelRow k (i,j.succ) u) ↔ Triangle.slot i j h ∈ G := by
  refine ⟨?_,fun hG ↦ ⟨i,j,h,u,rfl,hG⟩⟩
  rintro ⟨a,b,hab,v,hv,hG⟩
  have he := congrArg (address k) hv
  rw [NativeHints.address_pair,NativeHints.address_pair] at he
  obtain ⟨rfl,rfl,_⟩ := by simpa using he
  exact hG

theorem pair (G : Graph) (s : Ks) (U : set) (i j : Pos) (h : i ≠ j) (u : Dig) :
    change k G s U (levelRow k (i,j.succ) u) =
      if Triangle.slot i j h ∉ G ∧ i ∈ U ∧ j ∈ U then
        -((2:Q)^u.val) * (SparseClique.sign (modulus k) (s i) *
          SparseClique.sign (modulus k) (s j)) else 0 := by
  by_cases hg : Triangle.slot i j h ∈ G <;>
    simp [change,keep_pair k G i j h u,hg,SparseClique.pair,h]

theorem inactive (U V : set) (G : Graph) (hc : covers (indicator U) V G)
    (s : Ks) {c : Cols} (h : keep k G c) : shift k s (U \ V) c = 0 := by
  obtain ⟨i,j,hij,u,rfl,hg⟩ := h
  rw [SparseClique.pair]
  apply ite_eq_right
  rintro ⟨_,hi,hj⟩
  specialize hc _ hg
  rcases lt_or_gt_of_ne hij with h|h
  · simp [Triangle.slot,min_eq_left h.le,max_eq_right h.le,Half.pair_rank,
      hit,indicator] at hc
    simp only [Finset.mem_sdiff] at hi hj
    exact (hc hi.1 hj.1).elim hi.2 hj.2
  · simp [Triangle.slot,min_eq_right h.le,max_eq_left h.le,Half.pair_rank,
      hit,indicator] at hc
    simp only [Finset.mem_sdiff] at hi hj
    exact (hc hj.1 hi.1).elim hj.2 hi.2

end

/-! ## One affine translation for all the protected and modified rows -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "Bl" => gadgetBlock k

theorem direction_eq (s : Ks) (U : set) :
    direction (modulus k) s U = binaryEmbed s - binaryEmbed (FreshSphere.flip s U) := by
  funext i
  by_cases h : i ∈ U <;> cases hi : s i <;>
    simp [direction,FreshSphere.flip,h,hi,binaryEmbed,SparseClique.sign]

def maskAt (t : Ks) : Mask := (Bl * slope k (binaryEmbed t)).transpose

def biasAt (t : Ks) (z : Y) : Y := -(Bl *ᵥ cross k (binaryEmbed t)) + z

theorem single (s : Ks) (U : set) (z : Y) :
    sig s - shift k s U + z =
      binaryEmbed s ᵥ* maskAt k (FreshSphere.flip s U) + biasAt k (FreshSphere.flip s U) z := by
  rw [shift,← signal_product,direction_eq,← mulVec_sub, SparseClique.linearize,
    mulVec_sub,maskAt,biasAt,vecMul_transpose,mulVec_mulVec]
  rw [sub_eq_add_neg,add_assoc]

theorem remove (s : Ks) {U V : set} (h : V ⊆ U) :
    FreshSphere.flip s (U \ V) = FreshSphere.flip (FreshSphere.flip s U) V := by
  funext i
  by_cases hV : i ∈ V
  · simp [FreshSphere.flip,hV,h hV]
  simp [FreshSphere.flip,hV]

noncomputable def anchor (G : Graph) (V : set) (t : Ks) (c : Cols) : Ks :=
  if keep k G c then FreshSphere.flip t V else t

def linear (T : Cols → Ks) : Mask := Matrix.of fun i c ↦ maskAt k (T c) i c

def bias (T : Cols → Ks) (z : Y) : Y := fun c ↦ biasAt k (T c) z c

noncomputable def offset (G : Graph) (V : set) (t : Ks) (z : Y) : obs :=
  (-linear k (anchor k G V t),bias k (anchor k G V t) z)

theorem point (s : Ks) (U : set) (z : Y) (c : Cols) (T : Cols → Ks)
    (h : T c = FreshSphere.flip s U) :
    (sig s - shift k s U + z) c =
      (binaryEmbed s ᵥ* linear k T + bias k T z) c := by
  rw [single]
  simp only [Pi.add_apply,vecMul,linear,of_apply,bias,h]

theorem identity (s : Ks) (U V : set) (G : Graph) (hv : V ⊆ U)
    (hc : covers (indicator U) V G) (z : Y) (D : offer) :
    adj D s (sig s - change k G s U + z) =
      score (translated k s (offset k G V (FreshSphere.flip s U) z)) D := by
  rw [offset,← NativeHints.translate_body]
  apply congrArg (adj D s)
  funext c
  by_cases hg : keep k G c
  · have he := point k s (U \ V) z c (anchor k G V (FreshSphere.flip s U))
      (by rw [anchor,ite_eq_left hg,remove k s hv])
    simpa only [Pi.add_apply,Pi.sub_apply,change,ite_eq_left hg,
      inactive k U V G hc s hg] using he
  have he := point k s U z c (anchor k G V (FreshSphere.flip s U))
    (by rw [anchor,ite_eq_right hg])
  simpa only [Pi.add_apply,Pi.sub_apply,change,ite_eq_right hg] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMarks
