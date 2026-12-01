module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
@[expose] public section

/-! The public extraction bias is the actual stride-one NAND LUT's first
word. Its value is derived from the ordered writes for every supported
size at least two, rather than supplied as an independent arithmetic fact. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNandBias
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldPbsPublicInputs (stepped lut low)
open NativeUsizeMessage (Usize)

theorem fold_set_preserves {α : Type} (indices : List ℕ) (words : List α) (value : α) (position : ℕ)
    (away : ∀ index ∈ indices, index ≠ position) :
    (indices.foldl (fun words index => words.set index value) words)[position]? = words[position]? := by
  induction indices generalizing words with
  | nil => rfl
  | cons index rest ih =>
      rw [List.foldl_cons,ih _ (fun i member => away i (List.mem_cons_of_mem _ member)),
        List.getElem?_set_ne (away index List.mem_cons_self)]
theorem stepped_one (first last : ℕ) : stepped first last 1 = (List.range (last-first)).map (fun i => first+i) := by
  simp only [stepped,Nat.div_one,Nat.mod_one,ite_true,Nat.add_zero,Nat.mul_one]
theorem head (n : Usize) (words : List GoldWord) (large : 2 ≤ n.val) (computed : lut n 1 = some words) :
    words[0]? = some low := by
  unfold lut at computed
  split at computed
  · cases computed
  · cases Option.some.inj computed
    let middle := n.val/2+n.val/4
    have positive : 0 < middle := by dsimp only [middle]; omega
    have starts : stepped 0 middle 1 = 0::(List.range (middle-1)).map Nat.succ := by
      rw [stepped_one,Nat.sub_zero]
      simp only [Nat.zero_add]
      change (List.range middle).map (id : ℕ → ℕ) = _
      rw [List.map_id_fun]
      conv_lhs => rw [show middle = (middle-1)+1 by omega,List.range_succ_eq_map]
      rfl
    have first : ((stepped 0 middle 1).foldl (fun words index => words.set index low) (List.replicate n.val 0))[0]? = some low := by
      rw [starts,List.foldl_cons,fold_set_preserves _ _ _ _ (by
        intro index member
        obtain ⟨prior,_,same⟩ := List.mem_map.mp member
        omega)]
      exact List.getElem?_set_eq_of_lt _ (by simp only [List.length_replicate]; omega)
    have lastAway : ∀ index ∈ stepped middle n.val 1, index ≠ 0 := by
      intro index member
      rw [stepped_one] at member
      obtain ⟨prior,_,same⟩ := List.mem_map.mp member
      omega
    change ((stepped middle n.val 1).foldl (fun words index => words.set index (NativeGoldArithmetic.neg low))
      ((stepped 0 middle 1).foldl (fun words index => words.set index low) (List.replicate n.val 0)))[0]? = some low
    rw [fold_set_preserves _ _ _ _ lastAway]
    exact first
theorem value (n : Usize) (words : List GoldWord) (bias : GoldWord) (large : 2 ≤ n.val)
    (computed : lut n 1 = some words) (found : words[0]? = some bias) :
    bias = low ∧ goldValue bias = (NativeFields.goldilocksModulus/8 : ℕ) := by
  have same := Option.some.inj (found.symm.trans (head n words large computed))
  exact ⟨same,by rw [same]; rfl⟩

end FormalProof4FHE.HasteBoots.NativeGoldNandBias
