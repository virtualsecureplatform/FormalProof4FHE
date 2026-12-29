import FormalProof4FHE.LWE.GSWOneCircularSeedBudgetParameters

/-! # Security of all polynomial observers at the two explicit depths -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalDepth (observe)
open OuterLWE (value Close)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Layout Place encode belongs free)

open LocalLevels (Valid Uses Reads Raw)
open FreeSet (rounds)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem mono {k j a b c : ℕ} (hs : Fits k j a b) (h : c ≤ b) : Fits k j a c :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))).trans hs

theorem local_grows : Tendsto localDepth atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop n)] with i hi
  unfold localDepth
  omega

theorem global_grows : Tendsto globalDepth atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [local_grows.eventually (eventually_ge_atTop n),below,later] with i hi hj hu
  have hh : 0 < digits i := by unfold digits; omega
  have ha : localDepth i + 2 ≤ 5*span i/digits i := by
    rw [Nat.le_div_iff_mul_le hh,mul_comm]
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.succ_le_succ hj)))
  unfold globalDepth available
  omega

theorem valid (hl : regular) : Valid localIndex localDepth := by
  refine ⟨?_,below,small,paid hl (local_fits.mono fun _ hi ↦ mono hi (Nat.zero_le _))⟩
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop n)] with i hi
  unfold localIndex
  exact (hi.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    (Nat.lt_two_pow_self).le

theorem small_region (b : ℕ) :
    ∀ᶠ i in atTop, ∀ e : Partition i (localIndex i),
      (LocalLevels.omitted i (block i e) (localDepth i)).card ^ b ≤ i := by
  filter_upwards [small (4*b),IntervalBits.band_small (4*b)] with i hi hb
  intro e
  refine (Nat.pow_le_pow_left (LocalLevels.count_bits i (block i e) (localDepth i)) _).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [LocalInterval.block_card,← pow_mul,← pow_mul,mul_pow,show 2*(b*2) = 4*b by ring,sq i]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _).trans hi) hb

theorem secure (hl : regular) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (h : Uses localIndex localDepth F) : DigitSlice.Secure noise F :=
  LocalLevels.security (valid hl).paid P F hf h

theorem raw (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ e : Partition i (localIndex i), Raw i (block i e) (localDepth i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf ?_
  filter_upwards [h] with i hi
  obtain ⟨e,he⟩ := hi
  exact ⟨e,LocalLevels.raw_reads i he⟩

theorem global (hl : regular) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (h : ∀ᶠ i in atTop, Reads i Finset.univ (globalDepth i) (F i)) :
    DigitSlice.Secure noise F := by
  have hp : LocalLevels.Paid id globalDepth :=
    paid hl (full_fits.mono fun _ hi ↦ mono hi (Nat.zero_le _))
  refine LocalLevels.security hp P F hf ?_
  filter_upwards [h] with i hi
  obtain ⟨e⟩ := LocalLevels.exists_block (i := i) le_rfl
  have he : block i e = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [LocalInterval.block_card])
  exact ⟨e,by rw [he]; exact hi⟩

end FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
