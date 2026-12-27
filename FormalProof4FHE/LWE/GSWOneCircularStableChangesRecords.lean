import FormalProof4FHE.LWE.GSWOneCircularWeightedChangesDecay

/-! # Signed expansions from stable access records -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableChanges
open Filter
open RareShift (step diff Fixed chance touch)
open LocalChanges (Bound)
open WeightedChanges (Budget)
open PairCertificates (Admits)

section

variable {X J I V : Type} [AddCommGroup X] [Fintype J] [Fintype I]
  (E : X → X → Prop) (a : X → I → V) (S : I → Set J)
  (d : J → X) {q B : ℝ} {f : X → ℝ} {R : X → Finset I}

def hit (U : Finset I) := {j | ∃ i ∈ U, j ∈ S i}

def Records (f : X → ℝ) (R : X → Finset I) :=
  ∀ x, f x ≠ 0 → ∀ y, E x y → (∀ i ∈ R x, a y i = a x i) → R y = R x ∧ f y = f x

noncomputable def part (f : X → ℝ) (R : X → Finset I) (U : Finset I) (x : X) :=
  if R x = U then f x else 0

omit [Fintype I] [Fintype J] [AddCommGroup X] in
theorem equal (hs : Records E a f R) (U : Finset I) {x y : X} (hxy : E x y)
    (hyx : E y x) (ha : ∀ i ∈ U, a y i = a x i) :
    part f R U y = part f R U x := by
  have h (u v : X) (he : E u v) (hb : ∀ i ∈ U, a v i = a u i)
      (hp : part f R U u ≠ 0) : part f R U v = part f R U u := by
    have hu : R u = U := by by_contra h; simp [part,h] at hp
    have hn : f u ≠ 0 := by simpa [part,hu] using hp
    obtain ⟨hr,hf⟩ := hs u hn v he (by rw [hu]; exact hb)
    simp [part,hr,hf]
  by_cases hx : part f R U x = 0
  · by_cases hy : part f R U y = 0
    · exact hy.trans hx.symm
    exact (h y x hyx (fun i hi ↦ (ha i hi).symm) hy).symm
  exact h x y hxy ha hx

omit [Fintype I] [Fintype J] in
theorem invariant (hd : Admits E a S d) (hs : Records E a f R) (U : Finset I) :
    Fixed d (hit S U) (part f R U) := by
  intro j hj x
  exact equal E a hs U ((hd.2.1 x x j).mpr (hd.1 _))
    ((hd.2.1 (x+d j) x j).mp (hd.1 _))
    fun i hi ↦ hd.2.2 x j i fun h ↦ hj ⟨i,hi,h⟩

omit [Fintype J] [AddCommGroup X] in
theorem pieces (f : X → ℝ) (R : X → Finset I) : f = ∑ U, part f R U := by
  ext x
  simp [part,Finset.sum_apply]

omit [Fintype J] [AddCommGroup X] in
theorem absolute (f : X → ℝ) (R : X → Finset I) (x : X) :
    (∑ U, |part f R U x|) = |f x| := by
  simp [part,apply_ite abs]

theorem budget (hd : Admits E a S d) (hs : Records E a f R) (hq : 0 ≤ q)
    (hr : ∀ x, f x ≠ 0 → chance (hit S (R x)) ≤ q) (hb : ∀ x, |f x| ≤ B) :
    Budget d q B f := by
  let U (V : Finset I) := if ∃ x, f x ≠ 0 ∧ R x = V then hit S V else ∅
  refine ⟨Finset I,inferInstance,U,part f R,?_,fun x ↦ (absolute f R x).trans_le (hb x),pieces f R⟩
  intro V
  unfold U
  split
  · next h =>
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨hr x hx,invariant E a S d hd hs _⟩
  next h =>
    refine ⟨by simpa [chance] using hq,?_⟩
    have hz (x : X) : part f R V x = 0 := by
      unfold part
      split
      · next he => exact of_not_not fun hn ↦ h ⟨x,hn,he⟩
      rfl
    exact fun _ _ x ↦ (hz _).trans (hz x).symm

omit [Fintype I] in
theorem union_le (U : Finset I) : chance (hit S U) ≤ ∑ i ∈ U, chance (S i) := by
  simp only [chance,← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  split
  · next h =>
      obtain ⟨i,hi,hj⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) hi)
      · rw [ite_eq_left hj]
      split <;> norm_num
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem uniform (hd : Admits E a S d) (hs : Records E a f R) (hq : 0 ≤ q)
    {p : ℝ} (hp : ∀ i, chance (S i) ≤ p)
    (hr : ∀ x, f x ≠ 0 → (R x).card * p ≤ q) (hb : ∀ x, |f x| ≤ B) :
    Budget d q B f := by
  refine budget E a S d hd hs hq (fun x hx ↦ ?_) hb
  refine (union_le S _).trans ?_
  refine (Finset.sum_le_sum (s := R x) fun i _ ↦ hp i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact hr x hx

end

end FormalProof4FHE.LWE.GSWOneCircular.StableChanges
