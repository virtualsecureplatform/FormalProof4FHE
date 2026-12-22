module
public import FormalProof4FHE.TFHE.PBSQuarterMixPlan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.QuarterMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)

set_option exponentiation.threshold 150000
set_option maxRecDepth 20000

def rangePlan10 : ℕ → List Block
  | 0 => []
  | 1 => [.single 0]
  | d + 2 => .pair10 d :: rangePlan10 d

def rangePlan19 : ℕ → List Block
  | 0 => []
  | 1 => [.single 0]
  | d + 2 => .pair19 d :: rangePlan19 d

theorem rangePlan10_nonempty {d : ℕ} (hd : 0 < d) : rangePlan10 d ≠ [] := by
  rcases d with _ | _ | d <;> simp [rangePlan10] at hd ⊢

theorem rangePlan19_nonempty {d : ℕ} (hd : 0 < d) : rangePlan19 d ≠ [] := by
  rcases d with _ | _ | d <;> simp [rangePlan19] at hd ⊢

theorem rangePlan10_maxOrd (d : ℕ) : ∀ b ∈ rangePlan10 d, b.maxOrd < d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [rangePlan10]
  | one =>
    intro b hb
    simp only [rangePlan10, List.mem_singleton] at hb
    subst hb
    decide
  | more d ih0 _ =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [Block.maxOrd]
    · exact lt_trans (ih0 b hb') (by omega)

theorem rangePlan19_maxOrd (d : ℕ) : ∀ b ∈ rangePlan19 d, b.maxOrd < d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [rangePlan19]
  | one =>
    intro b hb
    simp only [rangePlan19, List.mem_singleton] at hb
    subst hb
    decide
  | more d ih0 _ =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [Block.maxOrd]
    · exact lt_trans (ih0 b hb') (by omega)

theorem rangePlan10_valid (d : ℕ) : planValid (rangePlan10 d) := by
  induction d using Nat.twoStepInduction with
  | zero => trivial
  | one => exact ⟨trivial, by simp⟩
  | more d ih0 _ =>
    exact ⟨ih0, fun b hb => rangePlan10_maxOrd d b hb⟩

theorem rangePlan19_valid (d : ℕ) : planValid (rangePlan19 d) := by
  induction d using Nat.twoStepInduction with
  | zero => trivial
  | one => exact ⟨trivial, by simp⟩
  | more d ih0 _ =>
    exact ⟨ih0, fun b hb => rangePlan19_maxOrd d b hb⟩

theorem rangePlan10_bits (d : ℕ) :
    planBits (rangePlan10 d) = (d / 2) * 9601 + (d % 2) * 4689 := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d ih0 _ =>
    simp only [rangePlan10, planBits, Block.bits, ih0]
    omega

theorem rangePlan19_bits (d : ℕ) :
    planBits (rangePlan19 d) = (d / 2) * 9796 + (d % 2) * 4689 := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d ih0 _ =>
    simp only [rangePlan19, planBits, Block.bits, ih0]
    omega

theorem rangePlan10_ready (L : List Z) (d : ℕ)
    (h : ∀ i < d, 10 ≤ (OrderMix.slice L i).length) :
    ∀ b ∈ rangePlan10 d, b.ready L := by
  induction d using Nat.twoStepInduction with
  | zero => simp [rangePlan10]
  | one =>
    intro b hb
    simp only [rangePlan10, List.mem_singleton] at hb
    subst hb
    exact h 0 (by omega)
  | more d ih0 _ =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨le_trans (by decide : 8 ≤ 10) (h d (by omega)), h (d + 1) (by omega)⟩
    · exact ih0 (fun i hi => h i (by omega)) b hb'

theorem rangePlan19_ready (L : List Z) (d : ℕ)
    (h : ∀ i < d, 19 ≤ (OrderMix.slice L i).length) :
    ∀ b ∈ rangePlan19 d, b.ready L := by
  induction d using Nat.twoStepInduction with
  | zero => simp [rangePlan19]
  | one =>
    intro b hb
    simp only [rangePlan19, List.mem_singleton] at hb
    subst hb
    exact le_trans (by decide : 10 ≤ 19) (h 0 (by omega))
  | more d ih0 _ =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨le_trans (by decide : 6 ≤ 19) (h d (by omega)), h (d + 1) (by omega)⟩
    · exact ih0 (fun i hi => h i (by omega)) b hb'

def orders19 {n : ℕ} (q : Tuple n) (d : ℕ) :=
  (Finset.range d).filter fun i => 19 ≤ (OrderMix.slice (List.ofFn q).tail i).length

theorem enough_bits {n : ℕ} (d : ℕ) (q : Tuple n) (B : ℕ)
    (h : (TwoWeights.scale tuned q) ^ 2 * OrderBand.factor n d * 2 ^ 56 ≤ 2 ^ B) :
    1 / 2 ^ B ≤ OrderBand.share d q := by
  have hh := TwoWeights.scale_pos tuned q
  rw [OrderBand.share, inv_pow, ← one_div, div_div, ← mul_assoc]
  exact one_div_le_one_div_of_le (by unfold OrderBand.factor; positivity) h

def fitsBits (g d m B : ℕ) : Bool :=
  decide (OrderBand.chargeBound g d m ≤ 2 ^ B)

theorem test_plan {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hnot : ¬ OrderBand.found cs)
    (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid d q)
    (ps : List Block) (hne : ps ≠ []) (hv : planValid ps)
    (hr : ∀ b ∈ ps, b.ready (List.ofFn q).tail) :
    ¬ fitsBits n d (Greedy.gaps cs) (planBits ps) := by
  intro hfit
  have hx := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hfit)
  rw [OrderBand.cast, Rat.cast_pow, Rat.cast_ofNat] at hx
  have hscale := (TwoWeights.inside tuned cs q hunpaid).2 d hi hg
  have hres : q ∈ Harmonic.residual (requests cs) :=
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hunpaid).1
  have hvpos := TwoWeights.scale_pos tuned q
  have hle : (TwoWeights.scale tuned q) ^ 2 * OrderBand.factor n d * 2 ^ 56 ≤
      2 ^ (planBits ps) := by
    refine le_trans ?_ hx
    unfold OrderBand.factor
    gcongr
  have hpass : OrderBand.passes q (OrderBand.share d q) :=
    passes_of_plan q ps hne hv hr (enough_bits d q (planBits ps) hle)
  exact hnot (OrderBand.found_of cs q hd hi hres hg hpass)

def limit10 (d : ℕ) : ℕ :=
  match d with
  | 7 => 5892
  | 8 => 5786
  | 9 => 5698
  | 10 => 5637
  | 11 => 5581
  | 12 => 5542
  | 13 => 5503
  | 14 => 5476
  | 15 => 5448
  | _ => 5428

def limit19 (d : ℕ) : ℕ :=
  match d with
  | 7 => 5924
  | 8 => 5823
  | 9 => 5730
  | 10 => 5673
  | 11 => 5614
  | 12 => 5578
  | 13 => 5536
  | 14 => 5511
  | 15 => 5480
  | _ => 5462

theorem limit10_ge_old (d : ℕ) (hd : 7 ≤ d) (hi : d ≤ 16) :
    OrderBand.limit d ≤ limit10 d := by
  interval_cases d <;> decide

theorem limit19_ge_limit10 (d : ℕ) (hd : 7 ≤ d) (hi : d ≤ 16) :
    limit10 d ≤ limit19 d := by
  interval_cases d <;> decide

theorem frontier10 : ∀ i : Fin 10,
    fitsBits (limit10 (7 + i.val)) (7 + i.val)
      (limit10 (7 + i.val) - 5268) (((7 + i.val) / 2) * 9601 + ((7 + i.val) % 2) * 4689) := by
  decide +kernel

theorem frontier19 : ∀ i : Fin 10,
    fitsBits (limit19 (7 + i.val)) (7 + i.val)
      (limit19 (7 + i.val) - 5268) (((7 + i.val) / 2) * 9796 + ((7 + i.val) % 2) * 4689) := by
  decide +kernel

theorem scarce10_unpaid {n d g : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hshort : ¬ Greedy.short cs) (hnot : ¬ OrderBand.found cs)
    (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ g)
    (ht : fitsBits g d (g - 5268) ((d / 2) * 9601 + (d % 2) * 4689)) :
    (OrderBand.orders q d).card < d := by
  by_contra! hge
  have hsub : OrderBand.orders q d ⊆ Finset.range d := Finset.filter_subset _ _
  have heq : OrderBand.orders q d = Finset.range d :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hge)
  have hall : ∀ i < d, 10 ≤ (OrderMix.slice (List.ofFn q).tail i).length := by
    intro i hi'
    have hmem : i ∈ OrderBand.orders q d := by
      rw [heq]
      exact Finset.mem_range.mpr hi'
    exact (Finset.mem_filter.mp hmem).2
  have hm : Greedy.gaps cs ≤ g - 5268 := by
    unfold Greedy.short at hshort
    unfold Greedy.gaps
    omega
  apply test_plan cs q hnot hd hi hunpaid hg (rangePlan10 d)
    (rangePlan10_nonempty (by omega)) (rangePlan10_valid d)
    (rangePlan10_ready _ d hall)
  rw [rangePlan10_bits]
  exact decide_eq_true ((OrderBand.increase hd hn hm).trans (of_decide_eq_true ht))

theorem scarce19_unpaid {n d g : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hshort : ¬ Greedy.short cs) (hnot : ¬ OrderBand.found cs)
    (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ g)
    (ht : fitsBits g d (g - 5268) ((d / 2) * 9796 + (d % 2) * 4689)) :
    (orders19 q d).card < d := by
  by_contra! hge
  have hsub : orders19 q d ⊆ Finset.range d := Finset.filter_subset _ _
  have heq : orders19 q d = Finset.range d :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hge)
  have hall : ∀ i < d, 19 ≤ (OrderMix.slice (List.ofFn q).tail i).length := by
    intro i hi'
    have hmem : i ∈ orders19 q d := by
      rw [heq]
      exact Finset.mem_range.mpr hi'
    exact (Finset.mem_filter.mp hmem).2
  have hm : Greedy.gaps cs ≤ g - 5268 := by
    unfold Greedy.short at hshort
    unfold Greedy.gaps
    omega
  apply test_plan cs q hnot hd hi hunpaid hg (rangePlan19 d)
    (rangePlan19_nonempty (by omega)) (rangePlan19_valid d)
    (rangePlan19_ready _ d hall)
  rw [rangePlan19_bits]
  exact decide_eq_true ((OrderBand.increase hd hn hm).trans (of_decide_eq_true ht))

theorem all10_unpaid {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hshort : ¬ Greedy.short cs) (hnot : ¬ OrderBand.found cs)
    (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ limit10 d) :
    (OrderBand.orders q d).card < d := by
  apply scarce10_unpaid cs q hshort hnot hd hi hunpaid hg hn
  have he := frontier10 ⟨d - 7, by omega⟩
  simpa only [Nat.add_sub_of_le hd] using he

theorem all19_unpaid {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (hshort : ¬ Greedy.short cs) (hnot : ¬ OrderBand.found cs)
    (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ limit19 d) :
    (orders19 q d).card < d := by
  apply scarce19_unpaid cs q hshort hnot hd hi hunpaid hg hn
  have he := frontier19 ⟨d - 7, by omega⟩
  simpa only [Nat.add_sub_of_le hd] using he

theorem levelSeven_all10 {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (h : LevelSeven.remains cs) (hd : 8 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSeven.finer cs) (hg : Quarter.grid d q) (hn : n ≤ limit10 d) :
    (OrderBand.orders q d).card < d := by
  have hob := LevelSeven.remains_orderBand cs h
  have hshort : ¬ Greedy.short cs := fun hs => hob.2.1 (.inl hs)
  have hnot : ¬ OrderBand.found cs := fun hf => hob.1 (.inr hf)
  have hunpaid : q ∈ TwoWeights.unpaid tuned cs :=
    (Finset.mem_filter.mp (LevelSeven.sub_finer cs hr)).1
  exact all10_unpaid cs q hshort hnot (by omega) hi hunpaid hg hn

theorem levelSeven_all19 {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)
    (h : LevelSeven.remains cs) (hd : 8 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSeven.finer cs) (hg : Quarter.grid d q) (hn : n ≤ limit19 d) :
    (orders19 q d).card < d := by
  have hob := LevelSeven.remains_orderBand cs h
  have hshort : ¬ Greedy.short cs := fun hs => hob.2.1 (.inl hs)
  have hnot : ¬ OrderBand.found cs := fun hf => hob.1 (.inr hf)
  have hunpaid : q ∈ TwoWeights.unpaid tuned cs :=
    (Finset.mem_filter.mp (LevelSeven.sub_finer cs hr)).1
  exact all19_unpaid cs q hshort hnot (by omega) hi hunpaid hg hn

end Circuit.QuarterMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
