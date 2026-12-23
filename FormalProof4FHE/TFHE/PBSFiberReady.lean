module
public import FormalProof4FHE.TFHE.PBSFiberLost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)
def subtree (os : List Op) (i : ℕ) := past (withRing s w.1) t w.2.2 w.2.1 (tree input os i)
local notation "pastOf" => subtree s t input w
local notation "allOf" => prior s t input w

theorem subfree {cs ds : List Cipher} {x : Cipher} (h : Free ⟨cs,x⟩)
    (ht : ∀ c ∈ ds, c ∈ cs) : Free ⟨ds,x⟩ := by
  obtain ⟨d,hp,he⟩ := h
  exact ⟨d,fun c hc => hp c (ht c hc),he⟩

theorem current_free (os : List Op) (p : Op) (h : pivot s t input w os p) :
    Free (record (withRing s w.1) t w.2.2 (tree input os p.1) (tree input os p.2) w.2.1) := by
  rw [record,query_eq]
  apply subfree h
  intro c hc
  exact (List.mem_append.mp hc).elim (past_mem s t input w os _ _) (past_mem s t input w os _ _)

theorem alone (os : List Op) (h : History.independent (allOf os)) (i : ℕ) :
    permits [] (pastOf os i) := by
  induction os generalizing i with
  | nil => exact trivial
  | cons p os ih =>
    rw [prior,History.independent] at h
    cases i with
    | zero =>
      change permits [] (past (withRing s w.1) t w.2.2 w.2.1
        (.gate (tree input os p.1) (tree input os p.2)))
      rw [past,permits,List.nil_append]
      exact current_free s t input w os p h.1
    | succ i => exact ih h.2 i

theorem together (os : List Op) (h : History.independent (allOf os)) (i j : ℕ) (hj : j < i) :
    permits (pastOf os i) (pastOf os j) := by
  induction os generalizing i j with
  | nil => exact trivial
  | cons p os ih =>
    rw [prior,History.independent] at h
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | succ j => exact ih h.2 i j (by omega)
      | zero =>
        change permits (pastOf os i) (past (withRing s w.1) t w.2.2 w.2.1
          (.gate (tree input os p.1) (tree input os p.2)))
        rw [past,permits,query_eq]
        apply subfree h.1
        intro c hc
        rcases List.mem_append.mp hc with hc|hc
        · exact past_mem s t input w os _ _ hc
        exact (List.mem_append.mp hc).elim (past_mem s t input w os _ _) (past_mem s t input w os _ _)

theorem tested_of_pivot (f : ℕ → Bool) (os : List Op) (o : Op)
    (h : History.independent (allOf os)) (hp : pivot s t input w os o) :
    test s t f input os o w := by
  let p := ordered o
  have he : request s t input w os p = request s t input w os o := by
    unfold p ordered
    split
    · exact swap_query _ _
    rfl
  have hm : pivot s t input w os p := by
    rw [pivot,plan,he]
    exact hp
  have hi : p.2 ≤ p.1 := by
    unfold p ordered
    split
    · change o.1 ≤ o.2; omega
    omega
  have hs : second (decide (p.1 = p.2)) (tree input os p.1) (tree input os p.2) =
      tree input os p.2 := by by_cases h : p.1 = p.2 <;> simp [second,h]
  left
  constructor
  · rw [hs]
    exact current_free s t input w os p hm
  right
  refine ⟨alone s t input w os h p.1,?_⟩
  rw [hs]
  rcases hi.eq_or_lt with he|hl
  · left;exact decide_eq_true he.symm
  exact .inr (together s t input w os h p.1 p.2 hl)

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
