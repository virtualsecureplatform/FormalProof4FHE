module
public import FormalProof4FHE.TFHE.PBSQuarterMixWalk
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
open Letters (WordPair letter)

inductive Block where
  | single (i : ℕ)
  | pair10 (j : ℕ)
  | pair19 (j : ℕ)
  deriving DecidableEq

def Block.minOrd : Block → ℕ
  | .single i => i
  | .pair10 j => j
  | .pair19 j => j

def Block.maxOrd : Block → ℕ
  | .single i => i
  | .pair10 j => j + 1
  | .pair19 j => j + 1

theorem Block.min_le_max (b : Block) : b.minOrd ≤ b.maxOrd := by
  cases b <;> simp [Block.minOrd, Block.maxOrd]

def Block.steps : Block → ℕ
  | .single _ => 5
  | .pair10 _ => 9
  | .pair19 _ => 8

theorem Block.steps_pos (b : Block) : 0 < b.steps := by
  cases b <;> simp [Block.steps]

def Block.cap : Block → ℕ
  | .single _ => 272
  | .pair10 _ => 18016
  | .pair19 _ => 4416

def Block.bits : Block → ℕ
  | .single _ => 4689
  | .pair10 _ => 9601
  | .pair19 _ => 9796

def Block.ready (L : List Z) : Block → Prop
  | .single i => 10 ≤ (OrderMix.slice L i).length
  | .pair10 j => 8 ≤ (OrderMix.slice L j).length ∧ 10 ≤ (OrderMix.slice L (j + 1)).length
  | .pair19 j => 6 ≤ (OrderMix.slice L j).length ∧ 19 ≤ (OrderMix.slice L (j + 1)).length

def planValid : List Block → Prop
  | [] => True
  | b :: bs => planValid bs ∧ ∀ b' ∈ bs, b'.maxOrd < b.minOrd

def planSteps : List Block → ℕ
  | [] => 0
  | b :: bs => b.steps + planSteps bs

def planCap : List Block → ℕ
  | [] => 1
  | b :: bs => b.cap * planCap bs

def planBits : List Block → ℕ
  | [] => 0
  | b :: bs => b.bits + planBits bs

def built (U : List Z) (ps : List Block) : Prop :=
  U.length = planSteps ps ∧
    (∀ a ∈ U, ∃ b ∈ ps, ∃ k, b.minOrd ≤ k ∧ k ≤ b.maxOrd ∧ OrderMix.layer k a) ∧
    ∀ z, OrderMix.paths U z ≤ planCap ps

theorem filter_complement_length {α : Type} (S : List α) (p : α → Bool) :
    (S.filter p).length + (S.filter (fun a => !p a)).length = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem split_quarter_sign (L : List Z) (j : ℕ)
    (h : 19 ≤ (OrderMix.slice L (j + 1)).length) :
    ∃ (s : Bool) (A : List Z),
      A.length = 10 ∧
      A.Subperm (OrderMix.slice L (j + 1)) ∧
      (∀ b ∈ A, OrderMix.layer (j + 1) b) ∧
      (∀ b ∈ A, (2 : Z) ^ j * b = point4 (if s then 1 else 3)) := by
  let S := OrderMix.slice L (j + 1)
  let p : Z → Bool := fun a => decide ((2 : Z) ^ j * a = point4 1)
  have hS : S.length = (OrderMix.slice L (j + 1)).length := rfl
  have hsum := filter_complement_length S p
  have hge : 10 ≤ (S.filter p).length ∨ 10 ≤ (S.filter (fun a => !p a)).length := by omega
  rcases hge with h1 | h3
  · refine ⟨true, (S.filter p).take 10, ?_, ?_, ?_, ?_⟩
    · rw [List.length_take, min_eq_left h1]
    · exact ((List.take_sublist 10 _).trans List.filter_sublist).subperm
    · intro b hb
      have hm := List.mem_filter.mp (List.mem_of_mem_take hb)
      exact of_decide_eq_true (List.mem_filter.mp hm.1).2
    · intro b hb
      have hm := List.mem_filter.mp (List.mem_of_mem_take hb)
      exact of_decide_eq_true hm.2
  · refine ⟨false, (S.filter (fun a => !p a)).take 10, ?_, ?_, ?_, ?_⟩
    · rw [List.length_take, min_eq_left h3]
    · exact ((List.take_sublist 10 _).trans List.filter_sublist).subperm
    · intro b hb
      have hm := List.mem_filter.mp (List.mem_of_mem_take hb)
      exact of_decide_eq_true (List.mem_filter.mp hm.1).2
    · intro b hb
      have hm := List.mem_filter.mp (List.mem_of_mem_take hb)
      have hlay : OrderMix.layer (j + 1) b := of_decide_eq_true (List.mem_filter.mp hm.1).2
      have hnot : ¬ (2 : Z) ^ j * b = point4 1 := by
        intro hp1
        have hpt : p b = true := decide_eq_true hp1
        rw [hpt] at hm
        exact Bool.noConfusion hm.2
      rcases layer_succ_quarter hlay with hp1 | hp3
      · exact False.elim (hnot hp1)
      · exact hp3

theorem lower_annihilates {U : List Z} {ps : List Block} {m : ℕ}
    (hb : built U ps) (hord : ∀ b' ∈ ps, b'.maxOrd < m) :
    ∀ a ∈ U, (2 : Z) ^ m * a = 0 := by
  intro a ha
  obtain ⟨b', hb', k, _, hkmax, hlay⟩ := hb.2.1 a ha
  exact OrderMix.smaller m a hlay (lt_of_le_of_lt hkmax (hord b' hb'))

theorem lower_not_layer {U : List Z} {ps : List Block} {m : ℕ}
    (hb : built U ps) (hord : ∀ b' ∈ ps, b'.maxOrd < m) :
    ∀ a ∈ U, decide (OrderMix.layer m a) = false := by
  intro a ha
  obtain ⟨b', hb', k, _, hkmax, hlay⟩ := hb.2.1 a ha
  exact decide_eq_false (OrderMix.distinct m a hlay (lt_of_le_of_lt hkmax (hord b' hb')))

theorem merge_two_layers (L A₁ A₀ W : List Z) (j : ℕ)
    (hsub1 : A₁.Subperm (OrderMix.slice L (j + 1)))
    (hsub0 : A₀.Subperm (OrderMix.slice L j))
    (hlay0 : ∀ a ∈ A₀, OrderMix.layer j a)
    (hsubW : W.Subperm L)
    (hW0 : ∀ a ∈ W, decide (OrderMix.layer j a) = false)
    (hW1 : ∀ a ∈ W, decide (OrderMix.layer (j + 1) a) = false) :
    (A₁ ++ (A₀ ++ W)).Subperm L := by
  have h0W : (A₀ ++ W).Subperm L :=
    OrderMix.separate L A₀ W (fun a => decide (OrderMix.layer j a)) hsub0 hsubW hW0
  refine OrderMix.separate L A₁ (A₀ ++ W) (fun a => decide (OrderMix.layer (j + 1) a)) hsub1 h0W ?_
  intro a ha
  rcases List.mem_append.mp ha with ha0 | haW
  · exact decide_eq_false (OrderMix.distinct (j + 1) a (hlay0 a ha0) (Nat.lt_succ_self j))
  · exact hW1 a haW

theorem rearrange_pair {α : Type} (X₁ X₀ U Y₁ Y₀ V : List α) :
    (((X₁ ++ X₀) ++ U) ++ ((Y₁ ++ Y₀) ++ V)).Perm
      ((X₁ ++ Y₁) ++ ((X₀ ++ Y₀) ++ (U ++ V))) := by
  rw [List.append_assoc X₁ X₀ U, List.append_assoc Y₁ Y₀ V]
  exact (OrderMix.cross X₁ (X₀ ++ U) Y₁ (Y₀ ++ V)).trans
    ((OrderMix.cross X₀ U Y₀ V).append_left (X₁ ++ Y₁))

theorem select (L : List Z) (ps : List Block)
    (hv : planValid ps) (hr : ∀ b ∈ ps, b.ready L) :
    ∃ U V, built U ps ∧ built V ps ∧ (U ++ V).Subperm L := by
  induction ps with
  | nil =>
    refine ⟨[], [], ?_, ?_, by simp [List.subperm_iff_count]⟩ <;>
      refine ⟨rfl, by simp, fun z => ?_⟩ <;>
      simp only [OrderMix.paths, planCap] <;> split <;> decide
  | cons b bs ih =>
    obtain ⟨hvbs, hord⟩ := hv
    obtain ⟨U, V, hu, hv', hsub⟩ := ih hvbs (fun b' hb' => hr b' (List.mem_cons_of_mem _ hb'))
    have hrb := hr b List.mem_cons_self
    have hW_lt : ∀ m, b.minOrd ≤ m → ∀ a ∈ U ++ V, decide (OrderMix.layer m a) = false := by
      intro m hm a ha
      have hord' : ∀ b' ∈ bs, b'.maxOrd < m := fun b' hb' => lt_of_lt_of_le (hord b' hb') hm
      rcases List.mem_append.mp ha with haU | haV
      · exact lower_not_layer hu hord' a haU
      · exact lower_not_layer hv' hord' a haV
    cases b with
    | single i =>
      let A := (OrderMix.slice L i).take 10
      have ha : A.length = 10 := by rw [List.length_take, min_eq_left hrb]
      have hlay : ∀ a ∈ A, OrderMix.layer i a := fun a hm =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
      refine ⟨A.take 5 ++ U, A.drop 5 ++ V, ?_, ?_, ?_⟩
      · refine ⟨by simp [planSteps, Block.steps, hu.1, ha], ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact ⟨.single i, List.mem_cons_self, i, le_rfl, le_rfl, hlay a (List.mem_of_mem_take h1)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hu.2.1 a h2
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using OrderMix.step U (A.take 5) z ((2 : Z) ^ i)
            (lower_annihilates hu hord) hu.2.2
            (fun a hm => hlay a (List.mem_of_mem_take hm))
            (by rw [List.length_take, ha]; rfl)
      · refine ⟨by simp [planSteps, Block.steps, hv'.1, ha], ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact ⟨.single i, List.mem_cons_self, i, le_rfl, le_rfl, hlay a (List.mem_of_mem_drop h1)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hv'.2.1 a h2
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using OrderMix.step V (A.drop 5) z ((2 : Z) ^ i)
            (lower_annihilates hv' hord) hv'.2.2
            (fun a hm => hlay a (List.mem_of_mem_drop hm))
            (by rw [List.length_drop, ha])
      · refine (OrderMix.cross (A.take 5) U (A.drop 5) V).subperm.trans ?_
        rw [List.take_append_drop]
        exact OrderMix.separate L A (U ++ V) (fun a => decide (OrderMix.layer i a))
          (List.take_sublist 10 _).subperm hsub (hW_lt i le_rfl)
    | pair10 j =>
      let A₁ := (OrderMix.slice L (j + 1)).take 10
      let A₀ := (OrderMix.slice L j).take 8
      have ha₁ : A₁.length = 10 := by rw [List.length_take, min_eq_left hrb.2]
      have ha₀ : A₀.length = 8 := by rw [List.length_take, min_eq_left hrb.1]
      have hlay₁ : ∀ a ∈ A₁, OrderMix.layer (j + 1) a := fun a hm =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
      have hlay₀ : ∀ a ∈ A₀, OrderMix.layer j a := fun a hm =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
      refine ⟨(A₁.take 5 ++ A₀.take 4) ++ U, (A₁.drop 5 ++ A₀.drop 4) ++ V, ?_, ?_, ?_⟩
      · refine ⟨by simp [planSteps, Block.steps, hu.1, ha₁, ha₀]; omega, ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h10 | hU
          · rcases List.mem_append.mp h10 with h1 | h0
            · exact ⟨.pair10 j, List.mem_cons_self, j + 1, Nat.le_succ j, le_rfl,
                hlay₁ a (List.mem_of_mem_take h1)⟩
            · exact ⟨.pair10 j, List.mem_cons_self, j, le_rfl, Nat.le_succ j,
                hlay₀ a (List.mem_of_mem_take h0)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hu.2.1 a hU
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using step_pair10 U (A₁.take 5) (A₀.take 4) z j
            (lower_annihilates hu hord) hu.2.2
            (fun a hm => hlay₁ a (List.mem_of_mem_take hm)) (by rw [List.length_take, ha₁]; rfl)
            (fun a hm => hlay₀ a (List.mem_of_mem_take hm)) (by rw [List.length_take, ha₀]; rfl)
      · refine ⟨by simp [planSteps, Block.steps, hv'.1, ha₁, ha₀]; omega, ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h10 | hV
          · rcases List.mem_append.mp h10 with h1 | h0
            · exact ⟨.pair10 j, List.mem_cons_self, j + 1, Nat.le_succ j, le_rfl,
                hlay₁ a (List.mem_of_mem_drop h1)⟩
            · exact ⟨.pair10 j, List.mem_cons_self, j, le_rfl, Nat.le_succ j,
                hlay₀ a (List.mem_of_mem_drop h0)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hv'.2.1 a hV
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using step_pair10 V (A₁.drop 5) (A₀.drop 4) z j
            (lower_annihilates hv' hord) hv'.2.2
            (fun a hm => hlay₁ a (List.mem_of_mem_drop hm)) (by rw [List.length_drop, ha₁])
            (fun a hm => hlay₀ a (List.mem_of_mem_drop hm)) (by rw [List.length_drop, ha₀])
      · refine (rearrange_pair (A₁.take 5) (A₀.take 4) U (A₁.drop 5) (A₀.drop 4) V).subperm.trans ?_
        rw [List.take_append_drop, List.take_append_drop]
        exact merge_two_layers L A₁ A₀ (U ++ V) j
          (List.take_sublist 10 _).subperm (List.take_sublist 8 _).subperm hlay₀ hsub
          (hW_lt j le_rfl) (hW_lt (j + 1) (Nat.le_succ j))
    | pair19 j =>
      obtain ⟨s, A₁, ha₁, hsub₁, hlay₁, hq₁⟩ := split_quarter_sign L j hrb.2
      let A₀ := (OrderMix.slice L j).take 6
      have ha₀ : A₀.length = 6 := by rw [List.length_take, min_eq_left hrb.1]
      have hlay₀ : ∀ a ∈ A₀, OrderMix.layer j a := fun a hm =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
      refine ⟨(A₁.take 5 ++ A₀.take 3) ++ U, (A₁.drop 5 ++ A₀.drop 3) ++ V, ?_, ?_, ?_⟩
      · refine ⟨by simp [planSteps, Block.steps, hu.1, ha₁, ha₀]; omega, ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h10 | hU
          · rcases List.mem_append.mp h10 with h1 | h0
            · exact ⟨.pair19 j, List.mem_cons_self, j + 1, Nat.le_succ j, le_rfl,
                hlay₁ a (List.mem_of_mem_take h1)⟩
            · exact ⟨.pair19 j, List.mem_cons_self, j, le_rfl, Nat.le_succ j,
                hlay₀ a (List.mem_of_mem_take h0)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hu.2.1 a hU
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using step_pair19 U (A₁.take 5) (A₀.take 3) z j s
            (lower_annihilates hu hord) hu.2.2
            (fun a hm => hq₁ a (List.mem_of_mem_take hm)) (by rw [List.length_take, ha₁]; rfl)
            (fun a hm => hlay₀ a (List.mem_of_mem_take hm)) (by rw [List.length_take, ha₀]; rfl)
      · refine ⟨by simp [planSteps, Block.steps, hv'.1, ha₁, ha₀]; omega, ?_, fun z => ?_⟩
        · intro a hm
          rcases List.mem_append.mp hm with h10 | hV
          · rcases List.mem_append.mp h10 with h1 | h0
            · exact ⟨.pair19 j, List.mem_cons_self, j + 1, Nat.le_succ j, le_rfl,
                hlay₁ a (List.mem_of_mem_drop h1)⟩
            · exact ⟨.pair19 j, List.mem_cons_self, j, le_rfl, Nat.le_succ j,
                hlay₀ a (List.mem_of_mem_drop h0)⟩
          · obtain ⟨b', hb', k, hk1, hk2, hk3⟩ := hv'.2.1 a hV
            exact ⟨b', List.mem_cons_of_mem _ hb', k, hk1, hk2, hk3⟩
        · simpa only [planCap, Block.cap] using step_pair19 V (A₁.drop 5) (A₀.drop 3) z j s
            (lower_annihilates hv' hord) hv'.2.2
            (fun a hm => hq₁ a (List.mem_of_mem_drop hm)) (by rw [List.length_drop, ha₁])
            (fun a hm => hlay₀ a (List.mem_of_mem_drop hm)) (by rw [List.length_drop, ha₀])
      · refine (rearrange_pair (A₁.take 5) (A₀.take 3) U (A₁.drop 5) (A₀.drop 3) V).subperm.trans ?_
        rw [List.take_append_drop, List.take_append_drop]
        exact merge_two_layers L A₁ A₀ (U ++ V) j
          hsub₁ (List.take_sublist 6 _).subperm hlay₀ hsub
          (hW_lt j le_rfl) (hW_lt (j + 1) (Nat.le_succ j))

set_option exponentiation.threshold 60000 in
theorem block_nat_le (b : Block) :
    b.cap ^ 2758 * 2 ^ b.bits ≤ 2 ^ (5399 * b.steps) := by
  cases b with
  | single _ => exact (by decide +kernel : 272 ^ 2758 * 2 ^ 4689 ≤ 2 ^ (5399 * 5))
  | pair10 _ => exact (by decide +kernel : 18016 ^ 2758 * 2 ^ 9601 ≤ 2 ^ (5399 * 9))
  | pair19 _ => exact (by decide +kernel : 4416 ^ 2758 * 2 ^ 9796 ≤ 2 ^ (5399 * 8))

theorem plan_nat_le (ps : List Block) :
    (planCap ps) ^ 2758 * 2 ^ (planBits ps) ≤ 2 ^ (5399 * planSteps ps) := by
  induction ps with
  | nil => simp [planCap, planBits, planSteps]
  | cons b bs ih =>
    simp only [planCap, planBits, planSteps, Nat.mul_pow, pow_add, Nat.mul_add]
    calc
      b.cap ^ 2758 * (planCap bs) ^ 2758 * (2 ^ b.bits * 2 ^ planBits bs)
          = (b.cap ^ 2758 * 2 ^ b.bits) * ((planCap bs) ^ 2758 * 2 ^ planBits bs) := by ring
      _ ≤ 2 ^ (5399 * b.steps) * 2 ^ (5399 * planSteps bs) :=
          Nat.mul_le_mul (block_nat_le b) ih

set_option exponentiation.threshold 20000 in
theorem cost_of_nat_le {r M B : ℕ} (h : M ^ 2758 * 2 ^ B ≤ 2 ^ (5399 * r)) :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) r (M ^ 2758) ≤ 1 / 2 ^ B := by
  have hcard : (1 / 2 ^ 5415 : ℝ) * (Fintype.card Z : ℝ) = 1 / 2 ^ 5399 := by
    rw [Fintype.card_fin]
    norm_num
  unfold PhaseSum.cost
  rw [hcard, div_pow, one_pow, ← pow_mul, one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem plan_cost (ps : List Block) :
    PhaseSum.cost (1 / 2 ^ 5415) (Fintype.card Z) (planSteps ps) ((planCap ps) ^ 2758) ≤
      1 / 2 ^ (planBits ps) :=
  cost_of_nat_le (plan_nat_le ps)

theorem planSteps_pos {ps : List Block} (h : ps ≠ []) : 0 < planSteps ps := by
  cases ps with
  | nil => contradiction
  | cons b _ =>
    simp only [planSteps]
    exact Nat.add_pos_left (b.steps_pos) _

theorem passes_of_plan {n : ℕ} (q : Tuple n) (ps : List Block)
    (hne : ps ≠ []) (hv : planValid ps)
    (hr : ∀ b ∈ ps, b.ready (List.ofFn q).tail)
    {c : ℝ} (hc : 1 / 2 ^ (planBits ps) ≤ c) :
    OrderBand.passes q c := by
  obtain ⟨U, V, hu, hv', hp⟩ := select (List.ofFn q).tail ps hv hr
  obtain ⟨A, rfl⟩ := OrderMix.witness U hu.1
  obtain ⟨B, rfl⟩ := OrderMix.witness V hv'.1
  exact ⟨planSteps ps, planCap ps, A, B, planSteps_pos hne, hp,
    OrderMix.bounded A hu.2.2, OrderMix.bounded B hv'.2.2, (plan_cost ps).trans hc⟩

end Circuit.QuarterMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
