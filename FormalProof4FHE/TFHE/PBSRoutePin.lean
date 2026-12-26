module
public import FormalProof4FHE.TFHE.PBSRouteSeek
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)

def pin : List Op → ℕ → Prop
  | [],_ => True
  | p::os,0 => pivot s t input w os p
  | _::os,i+1 => pin os i

local notation "pastOf" => subtree s t input w

theorem alone (os : List Op) (i : ℕ) (h : pin s t input w os i) :
    permits [] (pastOf os i) := by
  induction os generalizing i with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero =>
      change permits [] (past (withRing s w.1) t w.2.2 w.2.1
        (.gate (tree input os p.1) (tree input os p.2)))
      rw [past,permits,List.nil_append]
      exact current_free s t input w os p h
    | succ i => exact ih i h

theorem together (os : List Op) (i j : ℕ) (hj : j < i) (h : pin s t input w os j) :
    permits (pastOf os i) (pastOf os j) := by
  induction os generalizing i j with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | succ j => exact ih i j (by omega) h
      | zero =>
        change permits (pastOf os i) (past (withRing s w.1) t w.2.2 w.2.1
          (.gate (tree input os p.1) (tree input os p.2)))
        rw [past,permits,query_eq]
        apply subfree h
        intro c hc
        rcases List.mem_append.mp hc with hc|hc
        · exact past_mem s t input w os _ _ hc
        exact (List.mem_append.mp hc).elim (past_mem s t input w os _ _) (past_mem s t input w os _ _)

theorem raw (f : ℕ → Bool) (os : List Op) (o : Op)
    (hp : pivot s t input w os o) (h₁ : pin s t input w os o.1) (h₂ : pin s t input w os o.2)
    (hi : o.2 ≤ o.1) : rawTest s t f input os o w := by
  have hs : second (decide (o.1 = o.2)) (tree input os o.1) (tree input os o.2) =
      tree input os o.2 := by by_cases h : o.1 = o.2 <;> simp [second,h]
  left
  constructor
  · rw [hs]
    exact current_free s t input w os o hp
  right
  refine ⟨Route.alone s t input w os o.1 h₁,?_⟩
  rw [hs]
  rcases hi.eq_or_lt with he|hl
  · left;exact decide_eq_true he.symm
  exact .inr (Route.together s t input w os o.1 o.2 hl h₂)

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
