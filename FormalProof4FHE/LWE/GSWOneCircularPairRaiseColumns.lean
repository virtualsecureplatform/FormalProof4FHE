import FormalProof4FHE.LWE.GSWOneCircularInternalCountsSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleReal
import FormalProof4FHE.LWE.GSWOneCircularNativeExtendSamples

/-! # One smaller word for each unordered pair -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairRaise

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
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

/-! ## Raising one inner word to every upper level -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "m" => atRoot k
local notation "R" => ZMod (modulus (atRoot k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" => width k
local notation "w" => width (atRoot k)

def base (k : ℕ) := width (atRoot k) - 2 * scale k
def limit (k : ℕ) := 2 ^ (width (atRoot k) - 4 * scale k)

theorem room : 4*scale k + scale m ≤ w := by
  have hs := square_bound k
  unfold width scale
  rw [show (atRoot k + 1)^2 = (atRoot k)^2 + 2 * atRoot k + 1 by ring]
  omega

theorem legal (e : R) (he : e ∈ support (NativeExtend.medium m)) :
    (mag e).natAbs ≤ limit k :=
  (NativeExtend.medium_bound _ _ he).trans
    (Nat.pow_le_pow_right (by decide) (show scale m ≤ w - 4 * scale k by
      have := room k
      omega))

theorem wide (hk : m ≤ k) : w ≤ W :=
  Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2

theorem power (hk : m ≤ k) : padding k * 2 ^ base k = 2 ^ cutoff k := by
  have hw := wide k hk
  have hs := room k
  change 2 ^ (W - w) * 2 ^ (w - 2*scale k) = 2 ^ (W - 2*scale k)
  rw [← pow_add]
  congr 1
  omega

def lift (hk : m ≤ k) (b : Dig) (x : R) :=
  (2:Q)^(b.val-cutoff k) * high (modulus_split k hk) x

theorem lifted (hk : m ≤ k) (b : Dig) (hb : cutoff k ≤ b.val) :
    lift k hk b (2^base k) = (2:Q)^b.val := by
  have he : high (modulus_split k hk) (2^base k) = (2:Q)^cutoff k := by
    simpa only [power k hk,Nat.cast_pow,Nat.cast_ofNat] using
      NativeTriangle.high_nat (modulus_split k hk) (2 ^ base k)
  rw [lift,he,← pow_add,Nat.sub_add_cancel hb]

theorem bounded (hk : m ≤ k) (b : Dig) (x : R) (hx : (mag x).natAbs ≤ limit k) :
    (mag (lift k hk b x)).natAbs ≤ weight k := by
  have hw := wide k hk
  have hs := room k
  have hb : b.val < W := b.isLt
  rw [lift,show (2:Q)^(b.val-cutoff k) = ↑((2:ℕ)^(b.val-cutoff k)) by simp]
  refine (centeredRepr_mul_natAbs_le _ _).trans
    ((Nat.mul_le_mul (centeredRepr_natCast_natAbs_le _)
      ((high_bound (modulus_split k hk) x).trans (Nat.mul_le_mul_left _ hx))).trans ?_)
  change 2^(b.val-(W-2*scale k)) * (2^(W-w) * 2^(w-4*scale k)) ≤ 2 ^ (W-2*scale k)
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end

/-! ## One word for both orders of each distinct pair -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)

local notation "m" => atRoot k
local notation "mag" => LatticeCrypto.centeredRepr
variable (T : Finset (Fin (dimension k)))
local notation "pt" => {i : Fin (dimension k) // i ∈ T}

abbrev Pair := {p : pt × pt // p.1 < p.2}

local notation "pairIndex" => Pair k T
local notation "vec" => Pair k T → ZMod (modulus (atRoot k))

def order (a : NativeHints.Address k) (h : relevant k T a) : pairIndex :=
  let i : pt := ⟨a.1,h.1⟩
  let j : pt := ⟨a.2.1,h.2.1⟩
  if hl : i < j then ⟨(i,j),hl⟩ else
    ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hl) (fun e ↦ h.2.2.1 (congrArg Subtype.val e.symm))⟩

def mark (s : Ks) : vec := fun p ↦
  if s p.val.1.val = true ∧ s p.val.2.val = true then -(2^base k) else 0

theorem mark_order (s : Ks) (a : NativeHints.Address k) (h : relevant k T a) :
    mark k T s (order k T a h) =
      if s a.1 = true ∧ s a.2.1 = true then -(2^base k) else 0 := by
  unfold mark order
  dsimp
  split <;> simp [and_comm]

def place (hk : m ≤ k) : (vec) →+ Y where
  toFun z c := match address k c with
    | none => 0
    | some a => if h : relevant k T a then lift k hk a.2.2 (z (order k T a h)) else 0
  map_zero' := by
    funext c
    cases address k c <;> simp [lift]
  map_add' := by
    intro x y
    funext c
    simp only [Pi.add_apply]
    cases address k c with
    | none => simp
    | some a =>
      by_cases h : relevant k T a <;> simp [h,lift,mul_add]

theorem place_apply (hk : m ≤ k) (z : vec) (c : Cols) :
    place k T hk z c =
      match address k c with
      | none => 0
      | some a => if h : relevant k T a then lift k hk a.2.2 (z (order k T a h)) else 0 := rfl

theorem place_small (hk : m ≤ k) (e : vec) (he : ∀ p, (mag (e p)).natAbs ≤ limit k)
    (c : Cols) : (mag (place k T hk e c)).natAbs ≤ weight k := by
  rw [place_apply]
  split
  · simp [NativePad.cast_zero]
  split
  · exact bounded k hk _ _ (he _)
  simp [NativePad.cast_zero]

theorem signal (hk : m ≤ k) (s : Ks) : place k T hk (mark k T s) = upperPart k T s := by
  funext c
  refine NativeCarry.each k (P := fun j ↦ place k T hk (mark k T s) j = upperPart k T s j)
    ?_ ?_ c
  · intro i
    simp [place_apply,NativeHints.address_public,NativeHints.upper_public]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero =>
    have hh : ¬NativeHints.internal k T (i,0) := by simp [NativeHints.internal]
    erw [place_apply]
    simp [NativeHints.address_body,NativeHints.upper_elsewhere k _ _ _ _ hh]
  | succ j =>
    erw [place_apply,NativeHints.address_pair]
    by_cases h : i ∈ T ∧ j ∈ T ∧ i ≠ j
    · obtain ⟨hi,hj,hn⟩ := h
      rw [NativeHints.upper_pair k T s i j b hi hj hn]
      by_cases hb : cutoff k ≤ b.val
      · have hh : relevant k T (i,j,b) := ⟨hi,hj,hn,hb⟩
        simp only [hh,↓reduceDIte,mark_order,hb,true_and]
        split
        · rw [show lift k hk b (-(2^base k)) = -lift k hk b (2^base k) by simp [lift],
            lifted k hk b hb]
        simp [lift]
      simp [relevant,hb]
    have hh : ¬ NativeHints.internal k T (i,j.succ) := by simpa [NativeHints.internal] using h
    have hu : ¬relevant k T (i,j,b) := fun ha ↦ h ⟨ha.1,ha.2.1,ha.2.2.1⟩
    simp [hu,NativeHints.upper_elsewhere k _ _ _ _ hh]

end

/-! ## Embedding the smaller batch as a translation -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))
local notation "pt" => {i : Fin (dimension k) // i ∈ T}

local notation "vec" => Pair k T → ZMod (modulus (atRoot k))
local notation "raw" => Matrix {i : Fin (dimension k) // i ∈ T} (Pair k T)
  (ZMod (modulus (atRoot k)))

def form (s : Ks) (C : raw) : vec := ∑ i : pt, if s i then C i else 0

def mask (hk : m ≤ k) (C : raw) : Mask :=
  Matrix.of fun i ↦ if h : i ∈ T then place k T hk (C ⟨i,h⟩) else 0

theorem action (hk : m ≤ k) (s : Ks) (C : raw) :
    binaryEmbed s ᵥ* mask k T hk C = place k T hk (form k T s C) := by
  rw [form,vecMul_eq_sum,map_sum]
  rw [← Finset.sum_subset (Finset.subset_univ T)
      (fun i _ hi ↦ by
        have hv : mask k T hk C i = 0 := by funext c; simp [mask,hi]
        rw [hv,smul_zero])]
  rw [Finset.sum_subtype T (p := fun i ↦ i ∈ T) (fun _ ↦ Iff.rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh : mask k T hk C i = place k T hk (C i) := by funext c; simp [mask,i.property]
  rw [hh]
  cases he : s i <;> simp [binaryEmbed,he]

def upload (hk : m ≤ k) (z : (raw) × (vec)) : obs :=
  (mask k T hk z.1,place k T hk z.2)

def phase (s : Ks) (z : obs) : Y := z.2 - binaryEmbed s ᵥ* z.1

theorem phase_add (s : Ks) (x y : obs) : phase k s (x + y) = phase k s x + phase k s y := by
  simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

theorem known (s : Ks) : phase k s (adjust k T (record k T s)) = body k T s := by
  simp only [phase,adjust,vecMul_neg,zero_sub,neg_neg,vecMul_transpose,body,NativeHints.proxy,
    mulVec_mulVec]

theorem shift (s : Ks) (D : offer) (z : obs) :
    score (translated k s z) D = adj D s (phase k s z) := by
  rw [phase,sub_eq_add_neg,add_comm,← vecMul_neg,NativeHints.translate_body,neg_neg]

theorem value (hk : m ≤ k) (s : Ks) (C : raw) (e z : vec) :
    phase k s (upload k T hk (C,form k T s C + z + e) + adjust k T (record k T s)) =
      body k T s + place k T hk z + place k T hk e := by
  rw [phase_add,known]
  simp only [phase,upload,action,map_add]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRaise
