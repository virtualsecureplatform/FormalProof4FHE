import FormalProof4FHE.LWE.GSWOneCircularHalfMixerRemove
import FormalProof4FHE.LWE.GSWOneCircularMissingDigitSecurity
import FormalProof4FHE.LWE.GSWOneCircularEdgeReflectionSecurity

/-! # The decoded table when just one hint bit changes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintHole
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open TriangleCenter (yes)

open SampleMix (fixed)
open SignedError (symmetric)
open PairSyndrome (tag cut hint pad)
open ProjectedTags (phase)

/-! ## The two completions of one binary linear hint -/

section

/-! ## A fixed missing edge and a public correction for each choice of an endpoint -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "g" => PairSyndrome.halfStep k
local notation "Z" => IntervalOrdinary.correction k

def one (c : Col) : Rows := fun j ↦ decide (j=c)

def swap (c : Col) (X : Tr) : Tr := EdgeReflection.reflect k (one k c) X

def wrong (c : Col) (s : Ks) : Tag := tag k s (hint k s (one k c))

def patch (c : Col) (a : Bool) : Tr :=
  (Matrix.of fun i j ↦
    Pi.single (M := fun _ ↦ R) (Half.pair c).1 (if a ∧ j = c then -H else 0) i,0)

theorem lifted (c : Col) (a : Bool) (s : Ks) :
    phase s (patch k c a) c = if a then H * binaryEmbed s (Half.pair c).1 else 0 := by
  have he : (fun i ↦ (patch k c a).1 i c) =
      Pi.single (M := fun _ ↦ R) (Half.pair c).1 (if a then -H else 0) := by
    funext i
    simp [patch]
  simp only [ProjectedTags.phase,Pi.sub_apply,vecMul,he,dotProduct_single]
  cases a <;> simp [patch,mul_comm]

theorem genuine (c : Col) (s : Ks) :
    Z s c + phase s (patch k c (s (Half.pair c).2)) c = 0 := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [lifted,IntervalOrdinary.entry,Half.pair_rank]
  cases hv : s j <;> simp [binaryEmbed,hv]

theorem off (c : Col) (s : Ks) (j : Col) (hj : j ≠ c) :
    wrong k c s j = Z s j := by
  rw [← SingleHint.true_tag]
  change tag k s _ j = tag k s _ j
  simp [PairSyndrome.linear,hint,pad,one,hj,binaryEmbed]

theorem small_list (c : Col) (s : Ks) (j : Col) (hj : j ≠ c) :
    wrong k c s j = 0 ∨ wrong k c s j = -H := by
  rw [off k c s j hj]
  obtain ⟨i,l,h,rfl⟩ := Triangle.covers j
  rw [IntervalOrdinary.entry]
  cases hi : s i <;> cases hl : s l <;> simp [binaryEmbed,hi,hl]

theorem sign (c : Col) (s : Ks) :
    wrong k c s c = g ∨ wrong k c s c = -g := by
  rw [wrong,PairSyndrome.linear]
  have hv : hint k s (one k c) c = !(s (Half.pair c).1 ^^ s (Half.pair c).2) := by
    simp [hint,pad,cut,one]
  simp only [binaryEmbed,hv]
  cases s (Half.pair c).1 <;> cases s (Half.pair c).2 <;> simp

theorem shifted (c : Col) (a : Bool) (s : Ks) :
    2*(wrong k c s c + phase s (patch k c a) c) = H ∨
    2*(wrong k c s c + phase s (patch k c a) c) = -H := by
  rw [lifted,wrong,PairSyndrome.linear,← PairSyndrome.twice]
  have hv : hint k s (one k c) c = !(s (Half.pair c).1 ^^ s (Half.pair c).2) := by
    simp [hint,pad,cut,one]
  simp only [binaryEmbed,hv]
  cases a <;> cases s (Half.pair c).1 <;> cases s (Half.pair c).2 <;>
    simp <;> first | left; ring1 | right; ring1

end

end

/-! ## The complete signed table under a single changed hint -/

section

/-! ## Decoding the other completion is exactly one public reflection -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

theorem compose (h a : Rows) (X : Tr) :
    EdgeReflection.reflect k a (SingleHint.decode k h X) =
      SingleHint.decode k (Parity.combine a h) X := by
  let z : Rows := fun _ ↦ false
  have hr (u : Rows) : EdgeReflection.reflect k u (SingleHint.decode k z X) =
      SingleHint.decode k u X := by
    have ht := congrArg (EdgeReflection.reflect k u) (EdgeReflection.undo k u X)
    rw [EdgeReflection.action,show Parity.combine u u = z from by
      funext j; simp [Parity.combine,z],EdgeReflection.zero] at ht
    exact ht.symm
  rw [← hr h,EdgeReflection.action,hr]

theorem decoded (h : Rows) (X : Tr) :
    SingleHint.decode k (fun _ ↦ false) (X + SingleHint.hidden k h) =
      X + PairSyndrome.offset k h := by
  rw [EdgeReflection.decoded,SingleHint.sign_add,add_assoc,SingleHint.bit]
  have hp : Parity.combine (fun _ ↦ false) h = h := by funext j; simp [Parity.combine]
  rw [hp]
  congr 1

theorem law (c : Col) (s : Ks) (F : Test) :
    score (given sym Z s) (F ∘ swap k c) = score (given sym (wrong k c) s) F := by
  unfold swap
  rw [EdgeReflection.law,SingleHint.answer,TapePrivacy.score_eq]
  simp only [SingleHint.read,Function.comp_apply,decoded]
  unfold score
  rw [PartialSearch.event]
  exact HintBatches.fixed sym s (PairSyndrome.offset k (hint k s (one k c)))
    (fun X ↦ yes (F X))

theorem changed (c : Col) (F : Test) :
    score quad (F ∘ swap k c) = score (PackedTriangle.source sym (wrong k c)) F := by
  simp only [FirstParity.marginal,law]

theorem fixed_mean (s : Ks) (f : Tag) (F : Test) :
    score (fixed s f) F = TapePrivacy.maskMean s f F := by
  simp only [fixed,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem at_secret (Y : Ks → Tag) (s : Ks) (F : Test) :
    score (given sym Y s) F =
      expectation both fun e ↦ score (fixed s (e + Y s)) F := by
  simp only [TapePrivacy.score_eq,fixed_mean]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintHole
