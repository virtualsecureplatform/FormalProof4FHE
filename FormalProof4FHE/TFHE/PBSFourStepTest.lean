module
public import FormalProof4FHE.TFHE.PBSFourStepRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Circuit.Signed (mobile clear)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)
local notation "pastOf" => Fiber.subtree s t input w

def producer : List Op → ℕ → Prop
  | [],_ => True
  | p::os,0 => mobile s t input os p w
  | _::os,i+1 => producer os i

theorem pin_of_clear (os : List Op) (i : ℕ) (h : clear t s input w os) :
    producer s t input w os i := by
  induction os generalizing i with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero => exact h.1
    | succ i => exact ih _ h.2

theorem alone (os : List Op) (i : ℕ) (h : producer s t input w os i) :
    permitted [] (pastOf os i) := by
  induction os generalizing i with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero =>
      change permitted [] (past (withRing s w.1) t w.2.2 w.2.1
        (.gate (tree input os p.1) (tree input os p.2)))
      rw [past,permitted,List.nil_append]
      exact Signed.current s t w input os p h
    | succ i => exact ih i h

theorem together (os : List Op) (i j : ℕ) (hj : j < i) (h : producer s t input w os j) :
    permitted (pastOf os i) (pastOf os j) := by
  induction os generalizing i j with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | succ j => exact ih i j (by omega) h
      | zero =>
        change permitted (pastOf os i) (past (withRing s w.1) t w.2.2 w.2.1
          (.gate (tree input os p.1) (tree input os p.2)))
        rw [past,permitted,Fiber.query_eq]
        obtain ⟨d,hd,he⟩ := h
        refine ⟨d,fun c hc => hd c ?_,he⟩
        rcases List.mem_append.mp hc with hc|hc
        · exact Fiber.past_mem s t input w os _ _ hc
        exact (List.mem_append.mp hc).elim (Fiber.past_mem s t input w os _ _) (Fiber.past_mem s t input w os _ _)


theorem ready (p : ℕ → Bool) (os : List Op) (o : Op) (ho : o.2 ≤ o.1)
    (hc : mobile s t input os o w) (hl : producer s t input w os o.1)
    (hr : producer s t input w os o.2) :
    tests s t (tree input os o.1) (tree input os o.2)
      (logic p os o.1) (logic p os o.2) (decide (o.1 = o.2)) w.1 w.2.2 w.2.1 := by
  have hs : second (decide (o.1 = o.2)) (tree input os o.1) (tree input os o.2) =
      tree input os o.2 := by by_cases h : o.1 = o.2 <;> simp [second,h]
  refine ⟨?_,.inr ⟨alone s t input w os o.1 hl,?_⟩⟩
  · rw [hs]
    exact Signed.current s t w input os o hc
  rw [hs]
  rcases ho.eq_or_lt with he|ht
  · left;exact decide_eq_true he.symm
  exact .inr (together s t input w os o.1 o.2 ht hr)

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
