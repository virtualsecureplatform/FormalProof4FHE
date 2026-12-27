import FormalProof4FHE.LWE.GSWOneCircularMaskExchangeRows

/-! # Secret weight and the mass of decisions with many reads in a mask row -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MaskAverage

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

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open AdaptiveProjection (Model translated_bound)
open ReadGates (work Flags)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
  (BatchSize input negate scaleCost bundle Has)

open MaskExchange (Tracks slice)
open ReadFilter (bill gap)

/-! ## How often a chosen list contains few occupied rows -/

section

variable {n m : ℕ}
local notation "Key" => Fin m → Bool
local notation "Full" => Fin n → Bool
local notation "all" => (Finset.univ : Finset (Fin m))

def xorBy (y x : Key) : Key := fun i ↦ (x i ^^ y i)

theorem xor_twice (y : Key) : Function.Involutive (xorBy y) := by
  intro x
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [xorBy,hx,hy]

theorem project (e : Fin m ↪ Fin n) (f : Key → ℝ) :
    (𝔼 s : Full, f (s ∘ e)) = 𝔼 x, f x := by
  let g (s : Full) (y : Key) := f (xorBy y (s ∘ e))
  have h₁ (y : Key) : (𝔼 s : Full, f (s ∘ e)) = 𝔼 s, g s y := by
    let z := Function.extend e y (fun _ ↦ false)
    symm
    apply Fintype.expect_equiv (xor_twice z).toPerm
    intro s
    refine congrArg f ?_
    funext i
    simp only [Function.comp_apply,xorBy,Function.Involutive.coe_toPerm,z,
      Function.Injective.extend_apply e.injective]
  have h₂ (s : Full) : (𝔼 y, g s y) = 𝔼 y, f y := by
    apply Fintype.expect_equiv (xor_twice (s ∘ e)).toPerm
    intro y
    refine congrArg f ?_
    funext i
    simp only [xorBy,Function.Involutive.coe_toPerm,Bool.xor_comm]
  rw [← Finset.expect_const Finset.univ_nonempty (𝔼 s : Full, f (s ∘ e)) (ι := Key)]
  refine (Finset.expect_congr rfl (fun y _ ↦ h₁ y)).trans ?_
  rw [Finset.expect_comm]
  simp_rw [h₂,Finset.expect_const Finset.univ_nonempty]

def ones (y : Key) := (all).filter fun i ↦ y i = true

theorem unique : Function.Injective (ones (m := m)) := by
  intro x y he
  funext i
  have hh : i ∈ ones x ↔ i ∈ ones y := by rw [he]
  simpa [ones] using hh

def low (y : Key) := (ones y).card ≤ m/8

theorem low_count (hm : 24 ≤ m) :
    (Finset.univ.filter (low (m := m))).card ≤ 2^(6*(m/8)) := by
  let S := Finset.univ.filter (low (m := m))
  have hs : S.image ones ⊆ OmittedSites.short all (m/8) := by
    intro U hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact OmittedSites.mem.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hx).2⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ unique] at hh
  have hn : (all).card = m := by simp
  rw [pow_mul]
  exact (hh.trans (OmittedSites.number (by omega))).trans
    (OmittedSites.binomial (by omega) (by omega))

theorem rare (k : ℕ) (e : Fin m ↪ Fin n) (hm : 24 ≤ m) (hk : 4*k ≤ m) :
    (𝔼 s : Full, if low (s ∘ e) then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  refine le_trans (project e (fun y ↦ if low y then (1:ℝ) else 0)).le ?_
  apply MarkMatching.small
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  refine (Nat.mul_le_mul_right _ (low_count hm)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

/-! ## Separating decisions by their number of reads in one row -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "View" => StoredParity.Circuit.View k

variable {m : ℕ} [NeZero m] (e : Fin m ↪ Fin (dimension k))
local notation "Idx" => Fin m
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

def capacity := (k+1)^9/2^58

variable (G : Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k))

local notation:max "late" i:arg => ReadFilter.rest k (capacity k) (G (e i)) all
local notation:max "early" i:arg => NativeRecord.limit k (capacity k) (G (e i)) all

theorem active_univ : active all = Finset.univ := by
  ext c
  simp only [PairRecord.mem,Finset.mem_univ,and_self]

noncomputable def heavy (v : View) :=
  Finset.univ.filter fun i : Idx ↦ capacity k < (G (e i) v).card

def Few (D : offer) :=
  ∀ v, accept (D v) ≠ 0 → 16*(heavy k e G v).card ≤ m

variable {D : ViewObserver k}

omit [NeZero m] in
theorem early_tracks (h : Tracks k G D) (i : Idx) : Tracks k G (early i D) := by
  intro j X Z hx
  obtain ⟨he,hh⟩ := h j X Z hx
  refine ⟨he,?_⟩
  unfold test NativeRecord.limit
  rw [he]
  split
  · exact hh
  rfl

omit [NeZero m] in
theorem late_tracks (h : Tracks k G D) (i : Idx) : Tracks k G (late i D) := by
  intro j X Z hx
  obtain ⟨he,hh⟩ := h j X Z hx
  refine ⟨he,?_⟩
  unfold test ReadFilter.rest
  rw [he]
  split
  · rfl
  exact hh

omit [NeZero m] in
theorem early_few (D : offer) (i : Idx) : EndpointGates.Reads k (G (e i)) (early i D) := by
  intro x hx
  unfold NativeRecord.limit at hx
  rw [active_univ,Finset.univ_inter] at hx
  split at hx
  next h =>
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2^58)).mp h
  simp [Sketch.accept] at hx

omit [NeZero m] in
theorem late_few (h : Few k e G D) (i : Idx) : Few k e G (late i D) := by
  intro x hx
  unfold ReadFilter.rest at hx
  split at hx
  · simp [Sketch.accept] at hx
  exact h _ hx

theorem reduce (h : Few k e G D) (x : View) :
    (𝔼 i, accept (late i D x)) ≤ (1/16:ℝ) * accept (D x) := by
  have he (i : Idx) : accept (late i D x) =
      (if capacity k < (G (e i) x).card then (1:ℝ) else 0) * accept (D x) := by
    unfold ReadFilter.rest
    rw [active_univ,Finset.univ_inter]
    by_cases ha : (G (e i) x).card ≤ capacity k
    · simp [ha,not_lt.mpr ha,Sketch.accept]
    simp [ha,not_le.mp ha]
  simp_rw [he]
  rw [← Finset.expect_mul]
  by_cases hz : accept (D x) = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have := NeZero.pos m
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,mul_comm]
  exact_mod_cast h x hz

theorem expectation_le (ht : Few k e G D) (P : ProbComp View) :
    (𝔼 i, score P (late i D)) ≤ (1/16:ℝ) * score P D := by
  have he (B : offer) : score P B = expectation P (fun x ↦ accept (B x)) :=
    PartialSearch.event P B
  simp_rw [he]
  rw [← expectation_const_mul]
  unfold expectation
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (reduce k e G ht x) ENNReal.toReal_nonneg

theorem reduced (ht : Few k e G D) :
    (𝔼 i, bill k (late i D)) ≤ 1/16 * bill k D := by
  unfold bill
  rw [Finset.expect_comm,Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [Finset.expect_add_distrib,mul_add]
  simp only [as_message]
  exact add_le_add (expectation_le k e G ht _) (expectation_le k e G ht _)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskAverage
