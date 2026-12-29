module
public import FormalProof4FHE.HasteBoots.HayateGeometry

@[expose] public section
/-!
# Checking the table index and local row of every main coefficient

The digit tables are indexed by half and byte. A product or key
table packs both halves. In the one-gate Protocol 16 order the
borrow tables are 34 and 35, after the sixteen key tables.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryAddresses

open HayateReadRows (Plan)
open HayateLocations (Version count keyCount perGate side)
open WhirTableRows (offset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {v : Version} {k r : ℕ}
open HayateGeometry (stride tables height duplicated start within Rotation Switching)
open HayateLocations (digit flag flagRow product accumulator publicKey mainRow keyDigit
  increment borrow switchingKey side_le)

def At (p : Plan r) (table localRow : ℕ) (x : Fin r) :=
  ∃ i : Fin p.count, i.val = table ∧ ∃ j : Fin (p.layout.rows i),
    j.val = localRow ∧ p.global i j = x

theorem located {p : Plan (count v k)} (h : Rotation v k p) (t l : ℕ) (x : Fin (count v k))
    (lt : t < tables v k) (row : l < height v k t) (eq : start v k t + l = x.val) :
    At p t l x := by
  have ht : t < p.count := h.count.symm ▸ lt
  have hl : l < p.layout.rows ⟨t,ht⟩ := by rw [h.rows]; exact row
  refine ⟨⟨t,ht⟩,rfl,⟨l,hl⟩,rfl,?_⟩
  exact Fin.ext ((h.address _ _).trans eq)

theorem block (g : Fin k) (i : ℕ) (hi : i < stride v) (order : ¬ (v = .fused ∧ k = 1)) :
    let t := stride v * g.val+i
    t < tables v k ∧ start v k t = perGate v * g.val + within v i ∧
      height v k t = if i < 16 ∨ stride v-2 ≤ i then 3 else 6 := by
  dsimp only
  have gt : stride v * g.val + i < stride v * k := by
    have le := Nat.mul_le_mul_left (stride v) g.isLt
    rw [Nat.mul_succ] at le
    omega
  have pos : 0 < stride v := by cases v <;> decide
  refine ⟨lt_trans gt (by unfold tables; omega),?_⟩
  simp only [start,height,duplicated,ite_eq_right order,gt,ite_true,true_and,
    Nat.mul_add_div pos,Nat.div_eq_of_lt hi,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
    and_self]

def digitTable (v : Version) (g : Fin k) (b : Bool) (j : Fin 8) :=
  stride v*g.val + (8*side b+j.val)

def productTable (v : Version) (g : Fin k) := stride v*g.val+16

def flagTable (v : Version) (g : Fin k) (b : Bool) :=
  if v = .fused ∧ k = 1 then 34+side b else stride v*g.val + (stride v-2+side b)

def keyTable (v : Version) (k : ℕ) (h : Bool) (j : Fin 8) :=
  (if v = .fused ∧ k = 1 then 18 else stride v*k) + (8*side h+j.val)

variable {p : Plan (count v k)} (h : Rotation v k p) (g : Fin k) (b : Bool) (a : Fin 3)
include h

theorem digit_at (j : Fin 8) : At p (digitTable v g b j) a.val (digit v g b j a) := by
  have := side_le b
  by_cases order : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := order
    apply located h <;>
      simp [tables,digitTable,stride,digit,mainRow,perGate,height,duplicated,start] <;>
      (first | omega | split_ifs <;> omega)
  have lo : 18 ≤ stride v := by cases v <;> decide
  have small : 8*side b+j.val < 16 := by omega
  obtain ⟨lt,eq,sz⟩ := block g (8*side b+j.val) (show 8*side b+j.val < stride v by omega) order
  unfold digitTable
  apply located h _ _ _ lt
  · rw [sz,ite_eq_left (.inl small)]
    exact a.isLt
  rw [eq,within,ite_eq_left small]
  simp only [digit,mainRow]
  omega

theorem product_at : At p (productTable v g) (3*side b+a.val) (product v g b a) := by
  have := side_le b
  by_cases order : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := order
    apply located h <;> simp [productTable,tables,stride,product,mainRow,perGate,height,duplicated,start] <;>
      omega
  have lo : 19 ≤ stride v := by cases v <;> decide
  obtain ⟨lt,eq,sz⟩ := block g 16 (show 16 < stride v by omega) order
  unfold productTable
  apply located h _ _ _ lt
  · rw [sz,ite_eq_right (by omega)]
    omega
  rw [eq,within,ite_eq_right (by decide),ite_eq_left (by omega)]
  simp only [product,mainRow]
  omega

theorem flag_at : At p (flagTable v g b) a.val (flag v g b a) := by
  have := side_le b
  by_cases order : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := order
    apply located h <;> simp [flagTable,tables,stride,flag,flagRow,height,duplicated,start] <;>
      (first | omega | split_ifs <;> omega)
  have lo : 19 ≤ stride v := by cases v <;> decide
  have hi : 6 ≤ perGate v := by cases v <;> decide
  obtain ⟨lt,eq,sz⟩ := block g (stride v-2+side b)
    (show stride v-2+side b < stride v by omega) order
  rw [flagTable,ite_eq_right order]
  apply located h _ _ _ lt
  · rw [sz,ite_eq_left (by omega)]
    exact a.isLt
  rw [eq,within,ite_eq_right (by omega),ite_eq_right (by omega),flag,flagRow,dite_eq_right order]
  simp only [mainRow]
  omega

theorem key_at (half : Bool) (j : Fin 8) :
    At p (keyTable v k half j) (3*side b+a.val) (publicKey v b k half j a) := by
  have := side_le b
  have := side_le half
  by_cases order : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := order
    apply located h <;> simp [keyTable,tables,stride,publicKey,height,duplicated,start] <;>
      (first | omega | split_ifs <;> omega)
  rw [keyTable,ite_eq_right order]
  have lower : ¬ stride v*k+(8*side half+j.val) < stride v*k := by omega
  apply located h
  · unfold tables
    omega
  · simp only [height,duplicated,ite_eq_right order,lower,false_and,ite_false]
    omega
  simp only [start,ite_eq_right order,ite_eq_right lower,publicKey]
  omega

omit h in
theorem accumulator_at {p : Plan (count .fused k)} (hf : Rotation .fused k p) :
    At p (20*g.val+17) (3*side b+a.val) (accumulator g b a) := by
  have := side_le b
  apply located hf
  · simp [tables,stride]
    omega
  · simp [height,duplicated,stride]
    split_ifs <;> omega
  by_cases solo : k = 1
  · subst k
    simp [start,accumulator,mainRow,perGate]
    omega
  erw [(block (v := .fused) g 17 (by decide) (by simp [solo])).2.1]
  simp [within,stride,accumulator,mainRow,perGate]
  omega

end
end FormalProof4FHE.HasteBoots.HayateGeometryAddresses
