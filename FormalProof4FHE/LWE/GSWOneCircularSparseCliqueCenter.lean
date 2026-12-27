import FormalProof4FHE.LWE.GSWOneCircularFreshSphereComparison

/-! # The cost of encoding a binary key and a signed sparse displacement -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseClique
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)

/-! ## Paying for a minority subset of a random support -/

section

variable {n : ℕ}

def few (n h : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter fun B ↦ B.card ≤ h

def supports (n h : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard h

theorem size (n h : ℕ) : (supports n h).card = n.choose h := by simp [supports]

theorem few_le (h : ℕ) (hn : h ≤ n) : (few n h).card ≤ n.choose h * 2^h := by
  have ht : few n h ⊆ (supports n h).biUnion Finset.powerset := by
    intro B hb
    obtain ⟨U,hu,hv,he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B)
      (Finset.mem_filter.mp hb).2 (by simpa using hn)
    exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_powersetCard.mpr ⟨hv,he⟩,Finset.mem_powerset.mpr hu⟩
  calc
    _ ≤ _ := (Finset.card_le_card ht).trans Finset.card_biUnion_le
    _ = ∑ _ ∈ supports n h, 2^h := by
      refine Finset.sum_congr rfl fun U hu ↦ ?_
      rw [Finset.card_powerset,(Finset.mem_powersetCard.mp hu).2]
    _ = _ := by rw [Finset.sum_const,size,smul_eq_mul]

theorem tokens (h r : ℕ) (hn : 2*h ≤ n)
    (hc : 2^(3*h+r) ≤ (n-h).choose h) :
    (few n h).card * 2^r ≤ n.choose (2*h) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : h ≤ 2*h))
  rw [Nat.choose_mul (by omega : h ≤ 2*h),show 2*h-h = h by omega]
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (few_le h (by omega)))
    (Nat.choose_le_two_pow _ _)) ?_
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show h+(r+2*h) = 3*h+r by omega]
  exact Nat.mul_le_mul_left _ hc

theorem enough : ∀ᶠ k in atTop,
    2*halfSize k ≤ dimension k ∧
    (few (dimension k) (halfSize k)).card * 2^reserve k (twoWidths (atRoot k)) ≤
      (dimension k).choose (2*halfSize k) := by
  filter_upwards [eventually_ge_atTop 4096,eventually_ge_atTop (2^103)] with k hk hl
  have ha : 103 ≤ order k := Nat.le_log_of_pow_le (by decide) (hl.trans (Nat.le_succ _))
  have hh : 3*halfSize k ≤ spare k := by
    unfold spare halfSize
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have he := (Nat.add_le_add_right hh _).trans (FreshSphere.exponent k hk (by omega))
  have hx : halfSize k * 2^bits k + 2*halfSize k ≤ dimension k := by
    have hg := FreshSphere.places k (by omega)
    have hp : 2^1 ≤ 2^bits k := Nat.pow_le_pow_right (by decide) (by unfold bits; omega)
    rw [size_eq,halfSize,pow_succ (k+1) 4,mul_right_comm 11,← Nat.mul_assoc 2 11,
      ← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega,tokens _ _ (by omega) ?_⟩
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he) ?_
  rw [pow_mul]
  exact FreshSphere.choose_lower (by omega)

end

/-! ## Encoding a binary key displaced in an arbitrary signed direction -/

section

variable {n : ℕ}
local notation "Cell" => Finset (Fin n)
local notation "Key" => Bits n
variable {q : ℕ}

abbrev Code (n h : ℕ) := Bits n × ↥(few n h)

def orient (p a : Bool) : Bool := if p then a else !a

def wrong (s a : Key) (U : Cell) (p : Bool) :=
  U.filter fun i ↦ s i ≠ orient p (a i)

def side (s a : Key) (U : Cell) : Bool :=
  decide ((wrong s a U true).card ≤ (wrong s a U false).card)

theorem short (s a : Key) (U : Cell) {h : ℕ} (hu : U.card = 2*h) :
    (wrong s a U (side s a U)).card ≤ h := by
  have he : wrong s a U false = U.filter fun i ↦ ¬ s i ≠ orient true (a i) := by
    ext i
    cases hs : s i <;> cases ha : a i <;> simp [wrong,orient,hs,ha]
  have hh : (wrong s a U true).card + (wrong s a U false).card = U.card := by
    rw [he]
    exact Finset.card_filter_add_card_filter_not _
  by_cases h₀ : (wrong s a U true).card ≤ (wrong s a U false).card
  · rw [side,decide_eq_true h₀]
    omega
  rw [side,decide_eq_false h₀]
  omega

def trim (h : ℕ) (B : Cell) : ↥(few n h) :=
  if hb : B.card ≤ h then ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  else ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩

def encode (h : ℕ) (s a : Key) (U : Cell) : Code n h :=
  (FreshSphere.flip s U,trim h (wrong s a U (side s a U)))

theorem injective (h : ℕ) (s : Key) (a : Cell → Key) :
    Function.Injective (fun U ↦ encode h s (a U) U) := by
  intro U V he
  have hh : FreshSphere.flip s U = FreshSphere.flip s V := congrArg Prod.fst he
  rw [← flip_eq s U,← flip_eq s V,hh]

def sign (q : ℕ) (a : Bool) : ZMod q := if a then 1 else -1

def direction (q : ℕ) (a : Key) (U : Cell) : Fin n → ZMod q :=
  fun i ↦ if i ∈ U then sign q (a i) else 0

def center (q : ℕ) {h : ℕ} (c : Code n h) : Fin n → ZMod q :=
  fun i ↦ if i ∈ c.2.val then (if c.1 i then -1 else 2) else (if c.1 i then 1 else 0)

theorem formula (q : ℕ) (s a : Key) (U : Cell) (p : Bool) (i : Fin n) :
    (if i ∈ wrong s a U p then (if FreshSphere.flip s U i then (-1:ZMod q) else 2)
      else (if FreshSphere.flip s U i then 1 else 0)) =
      binaryEmbed s i - sign q p * direction q a U i := by
  by_cases hi : i ∈ U <;> cases p <;> cases hs : s i <;> cases ha : a i <;>
    simp [wrong,orient,FreshSphere.flip,sign,direction,binaryEmbed,hi,hs,ha] <;> ring

theorem center_eq (q h : ℕ) (s a : Key) (U : Cell) (hu : U.card = 2*h) (i : Fin n) :
    center q (encode h s a U) i =
      binaryEmbed s i - sign q (side s a U) * direction q a U i := by
  simp only [center,encode,trim,dite_eq_left (short s a U hu)]
  exact formula q s a U _ i

theorem code_card (n h : ℕ) :
    Fintype.card (Code n h) = 2^n * (few n h).card := by
  simp [Code,Bits]

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseClique
