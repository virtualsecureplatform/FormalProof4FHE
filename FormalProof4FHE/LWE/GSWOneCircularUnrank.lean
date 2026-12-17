import FormalProof4FHE.LWE.GSWOneCircularInteraction

/-! # Executable selection of a fixed-size subset

At a node with c completions and j positions still to select out of n,
exactly c*j/n completions select the first position. The remainder skip it.
The second output counts arithmetic and comparison operations and charges
one unit per position for shifting the output set. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction.Unrank

open Extrapolate.Binomial

theorem split (n j : ℕ) :
    (n+1).choose (j+1) * (j+1) / (n+1) = n.choose j := by
  rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def shift {n : ℕ} (S : Groups n) : Groups (n+1) := S.map (Fin.succEmb n)

@[simp] theorem zero_out {n : ℕ} (S : Groups n) : (0 : Fin (n+1)) ∉ shift S := by
  simp [shift, Finset.mem_map]

theorem shift_inj {n : ℕ} : Function.Injective (shift (n := n)) :=
  Finset.map_injective _

def go : (n : ℕ) → ℕ → ℕ → ℕ → Groups n × ℕ
  | 0, _, _, _ => (∅, 1)
  | _+1, 0, _, _ => (∅, 1)
  | n+1, j+1, c, k =>
    let b := c * (j+1) / (n+1)
    if k < b then
      let x := go n j b k
      (Finset.cons 0 (shift x.1) (zero_out _), x.2 + (n+8))
    else
      let x := go n (j+1) (c-b) (k-b)
      (shift x.1, x.2 + (n+8))

theorem go_cost (n j c k : ℕ) : (go n j c k).2 ≤ n*(n+8)+1 := by
  induction n generalizing j c k with
  | zero => simp [go]
  | succ n ih =>
    cases j with
    | zero => simp [go]
    | succ j =>
      rw [go]
      dsimp only
      split
      all_goals
        refine (Nat.add_le_add_right (ih _ _ _) (n+8)).trans ?_
        nlinarith

def select (n j k : ℕ) := (go n j (binom n j) k).1

theorem select_step (n j k : ℕ) :
    select (n+1) (j+1) k =
      if k < n.choose j then insert 0 (shift (select n j k))
      else shift (select n (j+1) (k - n.choose j)) := by
  unfold select
  simp only [correct, go, split]
  split
  · simp [Finset.cons_eq_insert]
  · rw [Nat.choose_succ_succ', Nat.add_sub_cancel_left]

theorem card (n j k : ℕ) (hk : k < n.choose j) : (select n j k).card = j := by
  induction n generalizing j k with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp at hk
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [select_step]
      rw [Nat.choose_succ_succ'] at hk
      split
      next h => rw [Finset.card_insert_of_notMem (zero_out _), shift, Finset.card_map, ih _ _ h]
      next h => rw [shift, Finset.card_map, ih _ _ (by omega : k - n.choose j < n.choose (j+1))]

theorem inject (n j k l : ℕ) (hk : k < n.choose j) (hl : l < n.choose j)
    (he : select n j k = select n j l) : k = l := by
  induction n generalizing j k l with
  | zero => cases j <;> simp at hk hl; omega
  | succ n ih =>
    cases j with
    | zero => simp at hk hl; omega
    | succ j =>
      rw [Nat.choose_succ_succ'] at hk hl
      rw [select_step, select_step] at he
      split_ifs at he with h₁ h₂ h₃
      · have he' := congrArg (fun s : Groups (n+1) ↦ s.erase 0) he
        simp only [Finset.erase_insert (zero_out _)] at he'
        exact ih _ _ _ h₁ h₂ (shift_inj he')
      · have := congrArg (fun s : Groups (n+1) ↦ (0 : Fin (n+1)) ∈ s) he
        simp at this
      · have := congrArg (fun s : Groups (n+1) ↦ (0 : Fin (n+1)) ∈ s) he
        simp at this
      · have := ih (j+1) (k - n.choose j) (l - n.choose j) (by omega) (by omega) (shift_inj he)
        omega

def decode (n j : ℕ) (k : Fin (n.choose j)) : ↥(layer n j) :=
  ⟨select n j k.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card n j _ k.isLt⟩⟩

theorem bijective (n j : ℕ) : Function.Bijective (decode n j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro k l he
    exact Fin.ext (inject n j k.val l.val k.isLt l.isLt (congrArg Subtype.val he))
  · rw [Fintype.card_coe, count, Fintype.card_fin]

theorem cost (n j k : ℕ) :
    (compute n j).2 + (go n j (binom n j) k).2 ≤ n*(n+12)+2 := by
  exact (Nat.add_le_add (compute_cost n j) (go_cost n j _ k)).trans (by nlinarith)

theorem split_width (n j : ℕ) (hj : j ≤ n) :
    n.choose j * j ≤ 2^(2*n) := by
  have hu : j ≤ 2^n := hj.trans (Nat.lt_two_pow_self).le
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow n j) hu

open OracleComp
open scoped FormalProof4FHE

def sampler (n j : ℕ) (hj : j ≤ n) : ProbComp ↥(layer n j) :=
  let _ : NeZero (binom n j) := ⟨by rw [correct]; exact Nat.choose_ne_zero hj⟩
  (fun k ↦ decode n j (Fin.cast (correct n j) k)) <$> ($ᵗ Fin (binom n j))

theorem uniform (n j : ℕ) (hj : j ≤ n) [SampleableType ↥(layer n j)] :
    evalDist (sampler n j hj) = evalDist ($ᵗ ↥(layer n j)) := by
  let _ : NeZero (binom n j) := ⟨by rw [correct]; exact Nat.choose_ne_zero hj⟩
  exact evalDist_map_bijective_uniform_cross _ _
    ((bijective n j).comp (finCongr (correct n j)).bijective)

theorem sampler_bind {α : Type} (n j : ℕ) (hj : j ≤ n)
    (T : Groups n → α → ProbComp Bool) (x : α) :
    (sampler n j hj >>= fun S ↦ T S.val x) =
      sampleAt n j hj (fun k ↦ T (decode n j k).val) x := by
  simp only [sampler, sampleAt, Extrapolate.draw, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]

end FormalProof4FHE.LWE.GSWOneCircular.Interaction.Unrank
