module
public import FormalProof4FHE.HasteBoots.HayateScalarRow
public import FormalProof4FHE.HasteBoots.HayateSourceGeometry
public import FormalProof4FHE.HasteBoots.HayateRegistry

@[expose] public section
/-!
# Scalar answers are evaluations of the lookup sources

A selected table may be the first occurrence of a repeated
commitment. Equality of its received words and the common
decoding threshold give equality of the relevant rows.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarSource

open HayateGoldSix (K)
open HayateAtomic (F)
open HayateCandidates (Row)
open HayateReadRows (Plan)
open HayateLocations (Version count keyCount stored)
open HayateLookupSources (half switching rotationAddr switchAddr)
open HayateSourceOrder (actual)
open HayateGeometry (Rotation Switching height duplicated)
open HayateGeometryAddresses (At)
open HayateGeometryAnswers (table)
open HayateDeferredTop (row)
open HayateBase (rows up overBase recover)
open HayateBundles (Matrix Tuple Code)
open HayateSparse (Trace)
open HayateTableAliases (Compatible)
open HayateDeferredWeights (point)
open HayateDeferredBytes (Question)
open HayateDeferredEval (low)
open HayateScalarMatrix (vector)
open HayateScalarQuery (Broadcast)
open HayateScalarRow (block high)
open WhirSharedSumcheck (folds)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {r n k d : ℕ} {p : Plan r} {q : Question} {xs : List K}
  {v : Version} {ys : Matrix n r} {c : Code n d} {u : Tuple r}

theorem same (agree : Compatible p ys) (mem : u ∈ c.list ys) :
    Compatible p (Trace.rows (d := d) u) :=
  fun i j h e s t eq => HayateRegistry.same_row mem (agree i j h e s t eq)

theorem locate (agree : Compatible p ys) (mem : u ∈ c.list ys)
    {i t : Fin p.count} (tag : p.layout.commit t = p.layout.commit i)
    (sizes : p.layout.rows t = p.layout.rows i) {y : Fin r} {j : ℕ}
    (addr : At p i.val j y) :
    row p (rows d u) d false q t j = low d false q (rows d u y) := by
  obtain ⟨i',eq,b,rfl,rfl⟩ := addr
  obtain rfl := Fin.ext eq
  have lt : b.val < p.layout.rows t := by rw [sizes]; exact b.isLt
  have h := same agree mem t i' tag sizes ⟨b.val,lt⟩ b rfl
  rw [row,dite_eq_left lt]
  apply congrArg (low d false q)
  funext l
  unfold HayateBase.rows
  rw [h]

theorem empty (form : Broadcast q xs) (size : xs.length = 21) (src : Row) (b : ℕ)
    (words : ∀ i < 2^18, src (2^18*b+i) = 0) :
    0 = vector (folds (xs.take 18) src b) := by
  rw [← block (d := 18) form (by decide) (by omega) (fun _ => 0) src b
    (fun i hi => by rw [words i hi,map_zero]),
    HayateScalarRow.pure_low form (by decide) (by omega),← HayateProductLayer.dot_read]
  funext i
  simp [WhirSharedSumcheck.dot,vector]

section Main
variable {p : Plan (count v k)} {ys : Matrix n (count v k)} {c : Code n 18}
    {u : Tuple (count v k)}

theorem rotation (shape : Rotation v k p) (agree : Compatible p ys)
    (base : overBase c ys) (mem : u ∈ c.list ys)
    (form : Broadcast q xs) (size : xs.length = 21) (g : Fin k) (j : Fin 18)
    {i t : Fin p.count} (num : i.val = actual v true k g.val j.val)
    (tag : p.layout.commit t = p.layout.commit i) (sizes : p.layout.rows t = p.layout.rows i) :
    (point q 3 15).fold (table v k p (rows 18 u) false q t) =
      vector (folds xs (half v j u g.val) 0) := by
  apply high form size
  intro b
  by_cases live : b.val % 4 < 3
  · let a : Fin 3 := ⟨b.val%4,live⟩
    obtain ⟨addr,h⟩ := HayateSourceGeometry.rotation shape g j a
    rw [← num] at addr h
    have ht : height v k t.val = 3 := by rw [← shape.rows,sizes,shape.rows,h]
    have dup : duplicated v k t.val := by
      by_contra bad
      simp [height,bad] at ht
    have found : stored (decide (duplicated v k t.val)) b = some a.val := by
      simp [stored,dup,live,a]
    simp only [table,Equiv.apply_symm_apply,found]
    rw [locate agree mem tag sizes addr]
    apply block form (by decide) (by omega)
    intro l hl
    rw [half,dite_eq_left g.isLt,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hl,add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hl,ite_eq_left b.isLt,dite_eq_left live,recover base mem]
  rw [HayateGeometryAnswers.pad _ _ _ _ _ _ _ (by omega)]
  apply empty form size
  intro l hl
  rw [half,dite_eq_left g.isLt,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hl,add_zero,
    ite_eq_left b.isLt,dite_eq_right live]

end Main

section Key
variable {p : Plan (keyCount k)} {ys : Matrix n (keyCount k)} {c : Code n 11}
    {u : Tuple (keyCount k)}

theorem key (shape : Switching k p) (agree : Compatible p ys)
    (base : overBase c ys) (mem : u ∈ c.list ys)
    (form : Broadcast q xs) (size : xs.length = 11) (g : Fin k) (j : Fin 25)
    {i t : Fin p.count} (num : i.val = actual v false k g.val j.val)
    (tag : p.layout.commit t = p.layout.commit i) (sizes : p.layout.rows t = p.layout.rows i) :
    row p (rows 11 u) 11 false q t 0 = vector (folds xs (switching v j u g.val) 0) := by
  have addr := HayateSourceGeometry.switching shape v g j
  rw [← num] at addr
  rw [locate agree mem tag sizes addr]
  have h := block (d := 11) form (by decide) (by omega) (rows 11 u (switchAddr v g j))
    (switching v j u g.val) 0 (by
      intro l hl
      rw [Nat.mul_zero,zero_add,switching,dite_eq_left g.isLt,ite_eq_left hl,recover base mem])
  rw [List.take_of_length_le size.le] at h
  exact h

end Key

end
end FormalProof4FHE.HasteBoots.HayateScalarSource
