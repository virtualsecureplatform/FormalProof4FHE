import FormalProof4FHE.LWE.GSWOneCircularCompactLevelsSecurity

/-! # A compact set of complete response levels for the fresh stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CompactRate
open Filter RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

open FreeSet (aux rounds)
open PrecisionBudget (span)
open DigitSlice (Observers)
open IntervalCover (noise)

open CompactParity (Slots)
open LocalLevels (Reads)
open IntervalBits (band)

open SeedBudget (extra)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open CompactLevels (Inside)

/-! ## An explicit depth from the subset bound -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => (k+1)
local notation "L" => span k
local notation "R" => rounds k
local notation "U" => Nat.log 2 (rounds k)
local notation "w" => width (FreeSet.index k)
local notation "D₀" => aux k
local notation "Hset" => Finset (Fin (dimension k))

def digits := R+3*U+18
def order := 5*L / digits k
def depth := order k - 2
def places := 2^(R+3*U+14)
def block := (3 * places k)^order k
def seeds := extra k + (5*L+7)*D₀ + 2*w

theorem room (hu : U + 9 ≤ R) : 2^(R-U-2) ≤ order k := by
  have hr : 1 ≤ R := by omega
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have hb : R ≤ 2^(U+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  refine (Nat.le_div_iff_mul_le (show 0 < digits k by unfold digits; omega)).mpr ?_
  calc
    _ ≤ 2^(R-U-2) * (10 * 2^(U+1)) := Nat.mul_le_mul_left _ (by unfold digits; omega)
    _ = 5 * 2^R := by
      rw [mul_left_comm,← pow_add,show R-U-2+(U+1) = R-1 by omega]
      conv => rhs; rw [← Nat.sub_add_cancel hr, pow_succ]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.ne_of_gt hl))

theorem count (hu : U + 9 ≤ R) :
    Fintype.card (Slots (seeds k) (depth k + 2)) ≤ block k := by
  have hr : 2 ≤ order k := le_trans (b := 2^(R-U-2))
    (Nat.le_self_pow (by omega) _) (room k hu)
  rw [depth,Nat.sub_add_cancel hr]
  apply CompactParity.count (m := places k) (by unfold places; exact Nat.one_le_pow _ _ (by decide))
  have hs : seeds k + 1 ≤ 2^(SeedBudget.digits k) := SeedBudget.slots k (by omega)
  refine (Nat.le_of_succ_le hs).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (room k hu))
  unfold places SeedBudget.digits
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem saving : block k * 2^(2*order k) ≤ K^5 := by
  have hm : 3*places k ≤ 2^(R+3*U+16) := by
    unfold places
    rw [show R+3*U+16 = 2+(R+3*U+14) by omega, pow_add 2 2]
    exact Nat.mul_le_mul_right _ (by decide)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm (order k))).trans ?_
  rw [← pow_mul,← pow_add,← add_mul,show R+3*U+16+2 = digits k by unfold digits; omega]
  have he : digits k * order k ≤ 5*L := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans ?_
  rw [mul_comm 5,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) _

theorem fits : block k ≤ N := by
  rw [size_eq]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(2*order k))).trans
    ((saving k).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem available (hu : U + 9 ≤ R) (T : Hset) (ht : block k ≤ T.card) :
    ∃ ι : Slots (seeds k) (depth k + 2) ↪ Fin N, Inside k ι T := by
  have h : Fintype.card (Slots (seeds k) (depth k + 2)) ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    exact (count k hu).trans ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans (Function.Embedding.subtype (· ∈ T)),fun p ↦ (e p).property⟩

theorem budget (T : Hset) {b : ℕ} (hb : b ≤ extra k) :
    SeedBudget.Enough k T.card (seeds k) b := by
  have hn : T.card ≤ N := by simpa using Finset.card_le_univ T
  unfold SeedBudget.Enough seeds
  rw [pow_add,pow_add,pow_mul 2 (5*L+7) D₀]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
    (Nat.pow_le_pow_left ((Nat.succ_le_succ hn).trans (SeedBudget.sizeBound k)) _))

end

/-! ## The leading constant and the fraction of constrained positions -/

section
variable (k : ℕ)
local notation "L" => span k
local notation "R" => rounds k

theorem short (hr : 1 ≤ R) : digits k ≤ 22*R := by
  unfold digits
  have := Nat.log_le_self 2 R
  omega

theorem old : SeedBudget.globalDepth k * (2*R) ≤ 5*L := by
  unfold SeedBudget.globalDepth SeedBudget.available
  exact (Nat.mul_le_mul (Nat.sub_le _ _)
    (show 2*R ≤ SeedBudget.digits k by unfold SeedBudget.digits; omega)).trans
    (Nat.div_mul_le_self _ _)

end

theorem little (c : ℕ) : ∀ᶠ i in atTop, c * digits i ≤ span i := by
  filter_upwards [FreeSet.ready,FreeSet.sparsity c] with i hh h
  have hr : 1 ≤ rounds i := hh.2.1
  refine (Nat.mul_le_mul_left c ((short i hr).trans ?_)).trans h
  unfold FreeSet.amount
  exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)

theorem growing : Tendsto depth atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [little (a+3)] with i hi
  have hd : a+3 ≤ 5 * span i / digits i :=
    (Nat.le_div_iff_mul_le (by unfold digits; omega)).mpr
      (hi.trans (Nat.le_mul_of_pos_left _ (by decide)))
  unfold depth order
  omega

theorem depth_le (k : ℕ) : depth k * rounds k ≤ 5 * span k := by
  unfold depth order
  exact (Nat.mul_le_mul (Nat.sub_le _ _) (show rounds k ≤ digits k by unfold digits; omega)).trans
    (Nat.div_mul_le_self _ _)

theorem approaches (c : ℕ) :
    ∀ᶠ i in atTop, (5*c-1)*span i ≤ c * rounds i * depth i := by
  filter_upwards [little (8*c),MaskLayers.lower_order (30*c)] with i h₁ h₂
  have he : 5 * span i ≤ (depth i+4) * digits i := by
    have hh := Nat.div_add_mod (5 * span i) (digits i)
    have ht := Nat.mod_lt (5 * span i) (show 0 < digits i by unfold digits; omega)
    have hl : 5 * span i / digits i + 1 ≤ depth i + 4 := by unfold depth order; omega
    refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
    rw [add_mul,one_mul,mul_comm _ (digits i)]
    omega
  have ha : 2*c*depth i * (3*Nat.log 2 (rounds i)+18) ≤ span i := by
    nlinarith only [Nat.mul_le_mul_left (depth i) h₂,depth_le i,Nat.zero_le (c*depth i)]
  have hb := Nat.mul_le_mul_left (2*c) he
  rw [Nat.sub_mul,one_mul]
  refine Nat.sub_le_iff_le_add.mpr ?_
  unfold digits at hb h₁
  linarith only [hb,h₁,ha]

theorem twice (c : ℕ) :
    ∀ᶠ i in atTop, (2*c-1) * SeedBudget.globalDepth i ≤ c * depth i := by
  filter_upwards [approaches (2*c),FreeSet.ready] with i ha h
  have hr : 1 ≤ rounds i := h.2.1
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * rounds i by omega)
  have hb : (2*c-1)*5 ≤ 5*(2*c)-1 := by omega
  nlinarith only [Nat.mul_le_mul_left (2*c-1) (old i),Nat.mul_le_mul_right (span i) hb,ha]

theorem vanishing (b : ℕ) : ∀ᶠ i in atTop, b * block i ≤ dimension i := by
  filter_upwards [growing.eventually (eventually_ge_atTop b)] with i hi
  rw [size_eq,mul_comm b]
  refine le_trans ?_ ((saving i).trans (Nat.le_mul_of_pos_left _ (by decide)))
  refine Nat.mul_le_mul_left _ (le_trans ?_ Nat.lt_two_pow_self.le)
  unfold depth at hi
  omega

theorem chosen (i : ℕ) : ∃ T : Finset (Fin (dimension i)), T.card = block i := by
  have h : block i ≤ (Finset.univ : Finset (Fin (dimension i))).card := by
    simpa using fits i
  obtain ⟨T,_,he⟩ := Finset.exists_subset_card_eq h
  exact ⟨T,he⟩

theorem at_most_twice (i : ℕ) :
    depth i ≤ 2*SeedBudget.globalDepth i + 3 := by
  have hh : SeedBudget.digits i ≤ 2 * digits i := by
    unfold SeedBudget.digits digits
    omega
  have ht : order i / 2 ≤ 5 * span i / SeedBudget.digits i := by
    unfold order
    rw [Nat.div_div_eq_div_mul,mul_comm _ 2]
    exact Nat.div_le_div_left hh (by unfold SeedBudget.digits; omega)
  unfold depth SeedBudget.globalDepth SeedBudget.available
  omega

theorem surplus (a : ℕ) :
    ∀ᶠ i in atTop, (span i + 1)^a ≤ 2^(order i) := by
  filter_upwards [FreeSet.ready, FreeSet.sparsity a] with i hh h
  have hr : 1 ≤ rounds i := hh.2.1
  have h₁ : span i + 1 ≤ 2^(rounds i + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  refine (Nat.pow_le_pow_left h₁ _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.le_div_iff_mul_le (show 0 < digits i by unfold digits; omega)).mpr ?_
  rw [mul_comm _ a, mul_assoc]
  refine (Nat.mul_le_mul_left a ?_).trans (h.trans (Nat.le_mul_of_pos_left _ (by decide)))
  refine (Nat.mul_le_mul (show rounds i + 1 ≤ 2 * rounds i by omega) (short i hr)).trans ?_
  unfold FreeSet.amount
  rw [show 2 * rounds i * (22 * rounds i) = 44 * rounds i^2 by ring]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hr (by decide))

theorem omissions (a : ℕ) :
    ∀ᶠ i in atTop, ∀ T : Finset (Fin (dimension i)), T.card = block i →
      (span i + 1)^a * (LocalLevels.omitted i T (depth i)).card ≤ (dimension i)^2 := by
  filter_upwards [surplus (a+4)] with i h
  intro T he
  have hb : band i ≤ (span i+1)^2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ i))) _
  refine (Nat.mul_le_mul_left _ (LocalLevels.count_bits i T (depth i))).trans ?_
  rw [he,mul_pow,mul_left_comm]
  have hx : (span i+1)^a * (band i)^2 ≤ 2^(order i) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)).trans ?_
    rw [← pow_mul,← pow_add]
    exact h
  rw [size_eq]
  have hz := Nat.pow_le_pow_left (saving i) 2
  rw [mul_pow] at hz
  refine (Nat.mul_le_mul_left _ (hx.trans ?_)).trans
    (hz.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ## The fresh key at the subset depth -/

section
local notation "ordinary" => OuterLWE.Secure FreeSet.index aux

theorem ready : ∀ᶠ i in atTop, Nat.log 2 (rounds i) + 9 ≤ rounds i := by
  simpa only [one_mul] using MaskLayers.lower_order 1

theorem labeled (hl : ordinary) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ (ι : Slots (seeds i) (depth i + 2) ↪ Fin (dimension i))
      (T : Finset (Fin (dimension i))), Inside i ι T ∧
        CompactLevels.Restores i ι T (extra i) (F i)) :
    DigitSlice.Secure noise F := by
  refine CompactLevels.secure hl P F hf ?_
  filter_upwards [h] with i hi
  obtain ⟨ι,T,ht,hr⟩ := hi
  exact ⟨_,_,_,ι,T,ht,budget i T le_rfl,hr⟩

theorem secure (hl : ordinary) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)), block i ≤ T.card ∧ Reads i T (depth i) (F i)) :
    DigitSlice.Secure noise F := by
  refine labeled hl P F hf ?_
  filter_upwards [h,ready] with i hi hu
  obtain ⟨T,ht,hr⟩ := hi
  obtain ⟨ι,he⟩ := available i hu T ht
  exact ⟨ι,T,he,CompactLevels.trivial_label i ι T _ (CompactLevels.covers i ι T hr)⟩

theorem raw (hl : ordinary) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)), block i ≤ T.card ∧
      LocalLevels.Raw i T (depth i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf ?_
  filter_upwards [h] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,LocalLevels.raw_reads i hr⟩

theorem global (hl : ordinary) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (h : ∀ᶠ i in atTop, Reads i Finset.univ (depth i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf ?_
  filter_upwards [h] with i hi
  exact ⟨_,by simpa using fits i,hi⟩

theorem family (hl : ordinary) :
    Operational.Reusable noise ∧
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      (∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)), block i ≤ T.card ∧ Reads i T (depth i) (F i)) →
        DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CompactRate
