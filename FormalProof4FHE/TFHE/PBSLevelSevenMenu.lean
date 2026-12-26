module
public import FormalProof4FHE.TFHE.PBSLevelSevenNumbers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}

theorem reconstruct (a : Z) (h : 2^(16-7) ∣ a.val) : point (Quarter.index 7 a) = a := by
  apply Fin.ext
  exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)

def oddSet (q : Tuple n) := Sparse.supp (fun j => 64 * q j)

theorem odd_of_nonzero (b : C) (h : 64 * point b ≠ 0) : odd b :=
  (by decide +kernel : ∀ v : C, 64 * point v ≠ 0 → v.val % 2 = 1) b h

theorem active (cs : Fin n → Cipher) (q : Tuple n) (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs)
    (hq : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid 7 q)
    (hu : ¬ Quarter.grid 6 q) : 1491 ≤ (oddSet q).card := by
  have hz : (fun j => 64 * q j) ≠ (0 : Tuple n) := by
    intro he
    refine hu fun j => ?_
    have hx : 64 * q j = 0 := congrFun he j
    rw [←reconstruct (q j) (hg j)] at hx ⊢
    exact (by decide +kernel : ∀ b : C, 64 * point b = 0 → 2^(16-6) ∣ (point b).val) _ hx
  have hh := ParityWalk.separated cs q h 64 hq hz
  rwa [show ParityWalk.cutoff n = 1490 by simp [ParityWalk.cutoff, hn]] at hh

theorem uniform (q : Tuple n) (hg : Quarter.grid 7 q) (h : 1491 ≤ (oddSet q).card) :
    ∃ b : C, odd b ∧ 24 ≤ (places q (point b)).card := by
  let f : Fin n → C := fun i => Quarter.index 7 (q i)
  let B := fun u : C => (oddSet q).filter fun i => f i = u
  by_contra hn
  have hc (u : C) : (B u).card ≤ if u.val % 2 = 1 then 23 else 0 := by
    have he (j) : j ∈ B u → q j = point u := fun hj =>
      (reconstruct _ (hg j)).symm.trans (congrArg point (Finset.mem_filter.mp hj).2)
    have hs : B u ⊆ places q (point u) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he j hj⟩
    rcases (B u).eq_empty_or_nonempty with hu | ⟨i, hi⟩
    · simp [hu]
    have ha : 64 * q i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [he i hi] at ha
    rw [ite_eq_left (show u.val % 2 = 1 from odd_of_nonzero _ ha)]
    exact (Finset.card_le_card hs).trans (Nat.le_of_not_gt fun hv =>
      hn ⟨u, odd_of_nonzero _ ha, hv⟩)
  have he : (oddSet q).card = ∑ u, (B u).card := by
    have hh := Finset.sum_fiberwise (oddSet q) f (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, B] using hh.symm
  have hh := he.trans_le (Finset.sum_le_sum fun u _ => hc u)
  have hx : ∑ u : C, (if u.val % 2 = 1 then (23 : ℕ) else 0) = 1472 := by decide +kernel
  rw [hx] at hh
  omega

theorem relative (q : Tuple n) (a : C) (ha : odd a) (hg : Quarter.grid 7 q) :
    ∃ f : Fin n → C, ∀ j, q j = point (a * f j) := by
  obtain ⟨b, hb⟩ := undo a ha
  refine ⟨fun j => b * Quarter.index 7 (q j), fun j => ?_⟩
  rw [←mul_assoc, hb, one_mul, reconstruct _ (hg j)]

theorem unit (a : C) (ha : odd a) : Function.Injective (fun b => point (a * b)) := by
  obtain ⟨u, hu⟩ := undo a ha
  intro x y h
  have he : a * x = a * y := inject h
  rw [←one_mul x, ←one_mul y, ←hu, mul_comm a u, mul_assoc, mul_assoc, he]

theorem count_ofFn_eq : ∀ {m : ℕ} (v : Fin m → C) (x : C),
    (Finset.univ.filter fun j : Fin m => v j = x).card = (List.ofFn v).count x
  | 0, _, _ => by simp
  | m + 1, v, x => by
    rw [Finset.card_filter, Fin.sum_univ_succ, List.ofFn_succ, List.count_cons,
      ←Finset.card_filter, count_ofFn_eq (fun j : Fin m => v j.succ) x]
    by_cases h0 : v 0 = x
    · simp [h0]; omega
    · have hne : (v 0 == x) = false := beq_false_of_ne h0
      simp [h0, hne]

theorem copies_one (q : Tuple n) (a : C) (v : Fin n → C) (ha : odd a)
    (hv : ∀ j, q j = point (a * v j)) (hc : 24 ≤ (places q (point a)).card) :
    16 ≤ ((List.ofFn v).tail).count 1 := by
  have hsub : places q (point a) ⊆ Finset.univ.filter (fun j : Fin n => v j = 1) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hqj : q j = point a := (Finset.mem_filter.mp hj).2
    rw [hv j, show point a = point (a * 1) by simp] at hqj
    exact unit a ha hqj
  have hcnt : 24 ≤ (List.ofFn v).count 1 := by
    rw [←count_ofFn_eq v 1]
    exact hc.trans (Finset.card_le_card hsub)
  cases hL : List.ofFn v with
  | nil => rw [hL] at hcnt; simp at hcnt
  | cons x xs =>
    rw [hL] at hcnt
    simp only [List.tail_cons]
    by_cases hx : x = 1
    · subst hx
      simp only [List.count_cons, BEq.rfl, ↓reduceIte] at hcnt
      omega
    · have hne : (x == (1 : C)) = false := beq_false_of_ne hx
      simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      omega
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
