module
public import FormalProof4FHE.HasteBoots.HayateBundles

@[expose] public section
/-!
# Successive field draws in a row fold

Each new scalar sees a fixed partial sum and one new row. If the new
sum lies in a subspace but the new row does not, this scalar is a line
exception. Reading the sequence backwards gives simultaneous row
membership even when the subspace is selected at the end.
-/
namespace FormalProof4FHE.HasteBoots.HayateStream

open HayateGoldSix (K)
open HayateBundles
open HayateCandidates (Book)
open WhirAgreement
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {r n d : ℕ} {I W : Type} [AddCommGroup W] [Module K W]

def accum (ys : Fin r → W) (t : Fin r → K) (j : ℕ) :=
  ∑ i, if i.val < j then t i • ys i else 0

theorem update (ys : Fin r → W) (t : Fin r → K) (j : Fin r) :
    accum ys t (j.val+1) = accum ys t j.val + t j • ys j := by
  have term (i : Fin r) :
      (if i.val < j.val+1 then t i • ys i else 0) =
      (if i.val < j.val then t i • ys i else 0) + (if i = j then t i • ys i else 0) := by
    split_ifs <;> first | omega | simp
  simp only [accum,term,sum_add_distrib]
  simp

theorem complete (ys : Fin r → W) (t : Fin r → K) :
    accum ys t r = mix ys t := by simp [accum,mix]

theorem reverseScan (C : I → Submodule K W) (ys : Fin r → W) (t : Fin r → K)
    (clean : ∀ j : Fin r, ¬ fails C (accum ys t j.val) (ys j) (t j))
    (i : I) (last : mix ys t ∈ C i) : ∀ j, ys j ∈ C i := by
  suffices ∀ m : ℕ, m ≤ r → accum ys t m ∈ C i → ∀ j : Fin r, j.val < m → ys j ∈ C i by
    rw [← complete] at last
    exact fun j => this r le_rfl last j j.isLt
  intro m
  induction m with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro hm h j hj
    let k : Fin r := ⟨m,hm⟩
    rw [update ys t k] at h
    have hk : ys k ∈ C i := by
      by_contra no
      exact clean k ⟨i,h,no⟩
    by_cases eq : j = k
    · exact eq.symm ▸ hk
    have prev : accum ys t m ∈ C i := by simpa using (C i).sub_mem h ((C i).smul_mem (t k) hk)
    exact ih (by omega) prev j (by have hne : j.val ≠ m := fun h => eq (Fin.ext h); omega)

def drop {F : Type} [Field F] (x y z : F) := y ≠ 0 ∧ x + z*y = 0

theorem drop_count {F : Type} [Field F] [Fintype F] (x y : F) : (univ.filter (drop x y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨ne,hv⟩ := (mem_filter.mp hv).2
  exact mul_right_cancel₀ ne (add_left_cancel (hv.trans (mem_filter.mp hw).2.2.symm))

theorem split {x y z : K} (clean : ¬ drop x y z) (eq : x+z*y = 0) : x = 0 ∧ y = 0 := by
  have h : y = 0 := by by_contra ne; exact clean ⟨ne,eq⟩
  exact ⟨by simpa [h] using eq,h⟩

theorem values (e : Fin r → K) (t : Fin r → K)
    (clean : ∀ j : Fin r, ¬ drop (accum e t j.val) (e j) (t j))
    (last : mix e t = 0) : ∀ j, e j = 0 := by
  refine reverseScan (fun _ : Unit => (⊥ : Submodule K K)) e t ?_ () last
  rintro j ⟨_,h,no⟩
  exact clean j ⟨no,h⟩

variable (a : Code n d) (ys : Matrix n r) (t : Fin r → K)

def rowRisk (j : Fin r) := fails (code a.xs (2^d-1) a.threshold) (accum ys t j.val) (ys j)

theorem row_count (size : n ≤ 2^21) (j : Fin r) :
    (univ.filter (rowRisk a ys t j)).card ≤ 2^74 := by
  refine (a.check.line HayateFold.sextic _ a.inj _ _).trans ?_
  refine (Nat.sub_le _ _).trans ?_
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)) (by decide)

theorem recover (clean : ∀ j, ¬ rowRisk a ys t j (t j))
    {p : K[X]} (hp : p ∈ (a.book (mix ys t)).list) :
    ∃ u ∈ a.list ys, p = mix u t := by
  have ht : 2^d-1 < a.threshold := by
    have h : 2^d ≤ a.threshold := (WhirClassicalRounds.numeric a.check.cert).1.1
    have : 0 < 2^d := by positivity
    omega
  have ok : ¬ rowBad (code a.xs (2^d-1) a.threshold) 0 ys t := by
    rintro ⟨i,h,h0 | ⟨j,hj⟩⟩
    · exact h0 (Submodule.zero_mem _)
    rw [zero_add] at h
    exact hj (reverseScan _ ys t clean i h j)
  have ⟨deg,many⟩ := a.many hp
  rw [← zero_add (mix ys t)] at many
  obtain ⟨b,u,db,du,eq,agree⟩ := affine_full a.xs _ ys a.inj ht t ok p
    (Nat.le_sub_one_of_lt deg) many
  have zero : b = 0 := by
    have h0 : (0 : K[X]).natDegree ≤ 2^d-1 := by simp
    have sz : 2^d-1 < (matchesAt a.xs 0 b).card := by
      apply lt_of_lt_of_le (ht.trans_le many)
      exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,((agree i).mp hi).1⟩)
    exact identified a.xs 0 a.inj b 0 db h0 sz (by simp)
  rw [zero,zero_add] at eq
  refine ⟨u,(a.mem ys u).mpr ⟨?_,_,many,fun i hi => ((agree i).mp hi).2⟩,eq⟩
  intro i
  have := du i
  have : 0 < 2^d := by positivity
  omega

end
end FormalProof4FHE.HasteBoots.HayateStream
