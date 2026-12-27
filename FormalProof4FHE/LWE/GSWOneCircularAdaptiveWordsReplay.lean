import FormalProof4FHE.LWE.GSWOneCircularAdditiveColumnsEnergy

/-! # Counting the total contribution of randomized adaptive queries -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveWords
open GSWSampling GSWSelfKey Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Sketch (Vec Bits Mask)
open Sketch.Noisy (depth)
open Sketch (accept Tree adaptive collect)
open AdditiveColumns (atShift change energy)

/-! ## Adding many observations using their total second moment -/

section

variable {q n m : ℕ} [NeZero q] {I : Type} [Fintype I]
variable (χ : ProbComp (ZMod q))

local notation "Mat" => Sketch.Mask q n m
local notation "Bod" => Vec q m
local notation "Test" => Sketch.Mask q n m → Vec q m → ℝ
local notation "T" => Bits n

theorem split (f : I → (Test)) (F : T → Bod) (s : T) :
    change χ (fun A y ↦ ∑ i, f i A y) F s = ∑ i, change χ (f i) F s := by
  have h (w : Bod) : atShift χ (fun A y ↦ ∑ i, f i A y) s w =
      ∑ i, atShift χ (f i) s w := by
    simp only [atShift,Finset.mul_sum]
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun A _ ↦ Finset.sum_comm
  simp only [change,h,Finset.sum_sub_distrib]

theorem sum_energy (f : I → (Test)) (F : T → Bod) {B : ℝ}
    (h : ∀ i, (∑ s, change χ (f i) F s ^ 2) ≤ B * energy (f i)) :
    (∑ s, change χ (fun A y ↦ ∑ i, f i A y) F s ^ 2) ≤
    Fintype.card I * B * ∑ i, energy (f i) := by
  simp_rw [split]
  refine le_trans (b := ∑ s, (Fintype.card I:ℝ) * ∑ i, change χ (f i) F s ^ 2)
    (Finset.sum_le_sum fun s _ ↦ ?_) ?_
  · have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ))
      (fun i ↦ change χ (f i) F s)
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using hh
  rw [← Finset.mul_sum,Finset.sum_comm,mul_assoc,Finset.mul_sum (a := B)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

theorem total (f : I → (Test)) (h : ∀ A y, (∑ i, f i A y ^ 2) ≤ 1) :
    (∑ i, energy (f i)) ≤ 1 := by
  simp only [energy,← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    Finset.expect_le Finset.univ_nonempty fun y _ ↦ h A y

theorem combined {d : ℕ} (hq : ∃ w : ℕ, q = 2^w) (L : I → Bod →+ Vec q d)
    (hh : Pr[⊥ | χ] = 0) {H : ℝ} (hH : 1 ≤ H)
    (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q) (f : I → Mat → Vec q d → ℝ) (F : T → Bod)
    (ht : ∀ A y, (∑ i, f i A (L i y) ^ 2) ≤ 1) :
    (∑ s, change χ (fun A y ↦ ∑ i, f i A (L i y)) F s ^ 2) ≤
    Fintype.card I * (2 * H^d) := by
  let K := fun i A y ↦ f i A (L i y)
  have h := sum_energy χ K F fun i ↦ AdditiveColumns.finite χ hq (L i) hh hH hm (f i) F
  exact h.trans (mul_le_of_le_one_right (by positivity) (total K ht))

end

/-! ## Randomized adaptive queries with access to the full mask -/

section

variable {q n m : ℕ}
local notation "Mat" => Sketch.Mask q n m
local notation "Bod" => Vec q m
local notation "Test" => Sketch.Mask q n m → Vec q m → ℝ
local notation "Word" => ZMod q

/-- A sum of functions of d additive observations, with a total square bound. -/
def Observed (f : Test) (d N : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (L : J → Bod →+ Vec q d) (K : J → Mat → Vec q d → ℝ),
    Fintype.card J ≤ N ∧
    (∀ A y, f A y = ∑ i, K i A (L i y)) ∧
    ∀ A y, (∑ i, K i A (L i y) ^ 2) ≤ 1

theorem accept_range (X : ProbComp Bool) : accept X ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one⟩

theorem accept_sq (X : ProbComp Bool) : accept X ^ 2 ≤ accept X := by
  rw [sq]
  exact mul_le_of_le_one_right (accept_range X).1 (accept_range X).2

theorem squares {I : Type} [Fintype I] (K : I → ProbComp Bool) (X : ProbComp Bool)
    (h : accept X = ∑ i, accept (K i)) : (∑ i, accept (K i) ^ 2) ≤ 1 := by
  refine le_trans ?_ (h.symm.le.trans (accept_range X).2)
  exact Finset.sum_le_sum fun i _ ↦
    accept_sq (K i)

theorem adaptive_observed {I C : Type} [Fintype I] [Fintype C] {d : ℕ}
    (L : I → Bod →+ Word) (coins : ProbComp C) (U : Mat → C → Tree I Word d)
    (f : Test) (h : ∀ A y, f A y =
      accept (coins >>= fun c ↦ Tree.run (fun i ↦ L i y) (U A c))) :
    Observed f d ((Fintype.card I)^d) := by
  let K := fun (p : Fin d → I) A y ↦ coins >>= fun c ↦ Tree.replay (U A c) p y
  refine ⟨Fin d → I,inferInstance,collect L,fun p A y ↦ accept (K p A y),
    by simp,?_,?_⟩
  · intro A y
    exact (h A y).trans (Tree.random_replay (fun i ↦ L i y) coins (U A))
  intro A y
  exact squares (fun p ↦ K p A (collect L p y)) _
    (Tree.random_replay (fun i ↦ L i y) coins (U A))

theorem measured {d : ℕ} (L : Bod →+ Vec q d) (K : Mat → Vec q d → ProbComp Bool) :
    Observed (fun A y ↦ accept (K A (L y))) d 1 := by
  refine ⟨Unit,inferInstance,fun _ ↦ L,fun _ A x ↦ accept (K A x),by simp,
    fun _ _ ↦ by simp,fun A y ↦ ?_⟩
  simpa using (accept_sq (K A (L y))).trans (accept_range _).2

theorem finite [NeZero q] {d N : ℕ} (hq : ∃ w : ℕ, q = 2^w)
    (χ : ProbComp Word) (hh : Pr[⊥ | χ] = 0) {H : ℝ} (hH : 1 ≤ H)
    (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q) (f : Test)
    (ho : Observed f d N) (F : Bits n → Bod) :
    (∑ s, change χ f F s ^ 2) ≤ (N:ℝ) * (2 * H^d) := by
  obtain ⟨J,hJ,L,K,hj,he,ht⟩ := ho
  rw [show f = fun A y ↦ ∑ i, K i A (L i y) from funext fun A ↦ funext (he A)]
  exact (combined χ hq L hh hH hm K F ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveWords
