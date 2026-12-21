module
public import FormalProof4FHE.TFHE.PBSLevelSevenBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic

def block128 : ℕ := 48 * 128

def packBase (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * packBase B ds

theorem packBase_lt {B : ℕ} (hB : 0 < B) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < B) → packBase B L < B ^ L.length
  | [], _ => by simp [packBase]
  | d :: ds, h => by
    have hd : d < B := h d List.mem_cons_self
    have hds : packBase B ds + 1 ≤ B ^ ds.length :=
      packBase_lt hB fun x hx => h x (List.mem_cons_of_mem _ hx)
    calc d + B * packBase B ds
      _ < B + B * packBase B ds := by omega
      _ = B * (packBase B ds + 1) := by ring
      _ ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hds
      _ = B ^ (d :: ds).length := by simp [pow_succ']

theorem packBase_append (B : ℕ) : ∀ (L1 L2 : List ℕ),
    packBase B (L1 ++ L2) = packBase B L1 + B ^ L1.length * packBase B L2
  | [], L2 => by simp [packBase]
  | d :: ds, L2 => by
    simp only [List.cons_append, packBase, packBase_append B ds L2, List.length_cons, pow_succ']
    ring

theorem packBase_zipAdd (B : ℕ) : ∀ (L1 L2 : List ℕ), L1.length = L2.length →
    packBase B (L1.zipWith (· + ·) L2) = packBase B L1 + packBase B L2
  | [], [], _ => by simp [packBase]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, packBase, packBase_zipAdd B as bs h]
    ring

theorem packBase_get {B : ℕ} (hB : 0 < B) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < B) → ∀ (i : ℕ) (hi : i < L.length),
      (packBase B L / B ^ i) % B = L[i]
  | [], _, _, hi => by simp at hi
  | d :: ds, hL, 0, _ => by
    have hd : d < B := hL d List.mem_cons_self
    simp only [pow_zero, Nat.div_one, packBase, List.getElem_cons_zero]
    rw [mul_comm B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  | d :: ds, hL, j + 1, hi => by
    have hd : d < B := hL d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < B := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hj : j < ds.length := by simp at hi; omega
    simp only [pow_succ', ←Nat.div_div_eq_div_mul, packBase, List.getElem_cons_succ]
    rw [mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hd, zero_add]
    exact packBase_get hB hds j hj

def rotRow (b : ℕ) (s : ℕ) : ℕ :=
  let b' := b % 128
  if b' == 0 then s
  else
    let d := 48 * b'
    let rem := block128 - d
    ((s % (1 <<< rem)) <<< d) + (s >>> rem)

def rotList {α : Type} (b : ℕ) (L : List α) : List α :=
  let b' := b % 128
  if b' == 0 then L
  else L.drop (128 - b') ++ L.take (128 - b')

theorem rotList_map {α β : Type} (b : ℕ) (f : α → β) (L : List α) :
    rotList b (L.map f) = (rotList b L).map f := by
  unfold rotList
  dsimp only
  split
  · rfl
  · simp [List.map_drop, List.map_take]

theorem rotList_id (a : C) :
    rotList a.val (List.ofFn (id : C → C)) = List.ofFn (fun x : C => x - a) :=
  (by decide +kernel :
    ∀ a : C, rotList a.val (List.ofFn (id : C → C)) = List.ofFn (fun x : C => x - a)) a

theorem rotList_ofFn {α : Type} (a : C) (f : C → α) :
    rotList a.val (List.ofFn f) = List.ofFn (fun x : C => f (x - a)) := by
  have hm : List.ofFn f = (List.ofFn (id : C → C)).map f := by
    rw [List.map_ofFn]
    rfl
  rw [hm, rotList_map, rotList_id, List.map_ofFn]
  rfl

theorem rotRow_pack (a : C) (f : C → ℕ) (hf : ∀ x : C, f x < 2^48) :
    rotRow a.val (packBase (2^48) (List.ofFn f)) =
      packBase (2^48) (List.ofFn fun x : C => f (x - a)) := by
  rw [←rotList_ofFn a f]
  unfold rotRow rotList
  have hmod : a.val % 128 = a.val := Nat.mod_eq_of_lt a.isLt
  simp only [hmod]
  by_cases ha : a.val = 0
  · rw [ha]; rfl
  · have hne : (a.val == 0) = false := beq_false_of_ne ha
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    let L := List.ofFn f
    let k := 128 - a.val
    have hlen : L.length = 128 := List.length_ofFn
    have hL : ∀ d ∈ L, d < 2^48 := by
      intro d hd
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hd
      exact hf x
    have hsplit : packBase (2^48) L =
        packBase (2^48) (L.take k) + (2^48)^k * packBase (2^48) (L.drop k) := by
      have heq := (List.take_append_drop k L).symm
      conv_lhs => rw [heq]
      rw [packBase_append, List.length_take, hlen, Nat.min_eq_left (by omega)]
    have hpow_rem : 2 ^ (block128 - 48 * a.val) = (2^48)^k := by
      rw [←pow_mul]
      refine congrArg (2 ^ ·) ?_
      unfold block128
      omega
    have hlo : packBase (2^48) (L.take k) < (2^48)^k := by
      have hlt := packBase_lt (Nat.two_pow_pos 48) (L := L.take k)
        (fun d hd => hL d (List.mem_of_mem_take hd))
      rwa [List.length_take, hlen, Nat.min_eq_left (by omega)] at hlt
    have hpk_pos : 0 < (2^48)^k := pow_pos (Nat.two_pow_pos 48) k
    have hmod_lo : packBase (2^48) L % (2^48)^k = packBase (2^48) (L.take k) := by
      rw [hsplit, mul_comm ((2^48)^k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    have hdiv_hi : (packBase (2^48) L >>> (block128 - 48 * a.val)) =
        packBase (2^48) (L.drop k) := by
      rw [Nat.shiftRight_eq_div_pow, hpow_rem, hsplit,
        mul_comm ((2^48)^k), Nat.add_mul_div_right _ _ hpk_pos,
        Nat.div_eq_of_lt hlo, zero_add]
    change ((packBase (2^48) L % (1 <<< (block128 - 48 * a.val))) <<< (48 * a.val)) +
        (packBase (2^48) L >>> (block128 - 48 * a.val)) =
      packBase (2^48) (L.drop k ++ L.take k)
    rw [Nat.one_shiftLeft, hpow_rem, hmod_lo, hdiv_hi, Nat.shiftLeft_eq,
      show 2 ^ (48 * a.val) = (2^48) ^ a.val by rw [pow_mul],
      packBase_append, List.length_drop, hlen, show 128 - k = a.val by omega]
    ring
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
