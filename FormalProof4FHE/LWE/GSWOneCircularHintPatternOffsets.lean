import FormalProof4FHE.LWE.GSWOneCircularHintVoteWeak

/-! # Absorbing all fixed discrepancies with one changed hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintPattern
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
open NativeBias (iid_average uniform_average)
open SharedColumn (post)

open SampleMix (fixed)
open SignedError (symmetric)
open PairSyndrome (tag hint pad)

open HintHole (test patch)
open EdgeReflection (reflect)

/-! ## Changing any fixed pattern of binary linear hints -/

section

/-! ## The reflected table when several entries are changed -/

section

variable (k : ℕ)
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "g" => PairSyndrome.halfStep k
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

def tags (p : Rows) (s : Ks) : Tag := tag k s (hint k s p)

theorem entry (p : Rows) (s : Ks) (j : Col) :
    tags k p s j = if p j then HintHole.wrong k j s j else Z s j := by
  rw [← SingleHint.true_tag]
  change tag k s _ j = if p j then tag k s _ j else tag k s _ j
  cases hp : p j <;>
    simp [PairSyndrome.linear,hint,pad,HintHole.one,hp,binaryEmbed]

theorem law (p : Rows) (s : Ks) (F : Test) :
    score (given sym Z s) (F ∘ reflect k p) = score (given sym (tags k p) s) F := by
  rw [EdgeReflection.law,SingleHint.answer,TapePrivacy.score_eq]
  simp only [SingleHint.read,Function.comp_apply,HintHole.decoded]
  unfold score
  rw [PartialSearch.event]
  exact HintBatches.fixed sym s (PairSyndrome.offset k (hint k s p))
    (fun X ↦ yes (F X))

theorem changed (p : Rows) (F : Test) :
    score quad (F ∘ reflect k p) = score (PackedTriangle.source sym (tags k p)) F := by
  simp only [FirstParity.marginal,law]

def base (p : Rows) (c : Col) : Tag := fun j ↦ if j ≠ c ∧ p j then g else 0

theorem selected (p : Rows) (c : Col) (hp : p c = true) (s : Ks) :
    (tags k p s - base k p c) c = HintHole.wrong k c s c := by
  simp [entry,hp,base]

theorem remainder (p : Rows) (c : Col) (s : Ks) (j : Col) (hj : j ≠ c) :
    (tags k p s - base k p c) j = 0 ∨ (tags k p s - base k p c) j = -H := by
  rw [Pi.sub_apply,entry,base]
  cases ht : p j
  · simp only [Bool.false_eq_true,↓reduceIte,and_false,sub_zero]
    rw [← HintHole.off k c s j hj]
    exact HintHole.small_list k c s j hj
  simp only [and_true,ite_eq_left hj,↓reduceIte]
  rcases HintHole.sign k j s with he|he
  · exact Or.inl (sub_eq_zero.mpr he)
  right
  rw [he,← PairSyndrome.twice]
  ring

end

end

/-! ## A single changed coordinate absorbs every other fixed discrepancy -/

section

/-! ## One changed position covers any number of other changes -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "fee" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

theorem drop (p : Rows) (c : Col) (hp : p c = true) (a : Bool) (F : Test) :
    |score quad (test k c a F ∘ reflect k p) -
      score (PackedTriangle.source sym (HintHole.residual k c))
        (post (base k p c) (test k c a F))| ≤ SampleTest.charge k := by
  rw [changed,SharedColumn.source,SharedColumn.source]
  refine uniform_average _ _ fun s ↦ iid_average _ _ _ fun e he ↦ ?_
  have hb := SignedError.supported k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he c)
  have hm : (mag ((e + base k p c) c)).natAbs ≤ B := by simpa [base] using hb
  have ht := HalfMixer.erase c (patch k c a) S t B s _ _ H hm (remainder k p c s)
    (by rw [selected k p c hp s]; exact HintHole.shifted k c a s) F
  rw [selected k p c hp s,show e + base k p c + (tags k p s - base k p c) = e + tags k p s by
    abel] at ht
  unfold SharedColumn.post
  rw [SampleMix.body,add_right_comm e (HintHole.residual k c s)]
  exact ht

theorem price (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    (p : Rows) (c : Col) (a : Bool) :
    Mixture T (post (base k p c) (test k c a F))
      ((FirstMask.budget (FirstMask.budget P)).eval k) := by
  apply TableMoment.grow (SharedColumn.post_size (base k p c) (HintHole.efficient k P hf c a))
  have h := FirstMask.bound k (FirstMask.budget P)
  unfold FirstMask.gates at h
  omega

theorem unmatched (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget (FirstMask.budget (FirstMask.budget P))).eval k) δ)
    (p : Rows) (c : Col) (hp : p c = true) (a : Bool) :
    |score quad (test k c a F ∘ reflect k p) - score coin F| ≤ SampleTest.charge k + (δ+δ) := by
  have h := HintHole.ordinary k c _ (price k P hf p c a) hc
  unfold SharedColumn.post HintHole.test at h
  rw [TableParity.translated,HalfMixer.uniform] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (drop k p c hp a F) h)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintPattern
