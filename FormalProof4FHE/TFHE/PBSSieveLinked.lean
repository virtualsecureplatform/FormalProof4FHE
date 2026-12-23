module
public import FormalProof4FHE.TFHE.PBSSieveConditional
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

local notation "X" => gap bits t d rows os p q r
local notation "Y" => cost bits t d rows os p q 41

theorem fewer (hl : Fiber.linked os) : number n os ≤ os.length-5176 := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    by_cases h : (o::os).length ≤ 5176
    · rw [number,ite_eq_left (linked _ (n := n) hl h)]
      exact Nat.zero_le _
    have hx := ih hl.2
    rw [List.length_cons] at h
    have he : number n os + 1 ≤ os.length + 1 - 5176 := by omega
    rw [number,List.length_cons]
    split
    · exact Nat.zero_le _
    split
    · exact (Nat.le_succ _).trans he
    exact he

theorem self_count (l : ℕ) : number n (chain l) ≤ l - 5176 := by
  simpa only [chain,List.length_replicate] using fewer (n := n) _ (Fiber.self_linked l)

set_option maxRecDepth 20000 in
theorem link_credit (H : Hybrid.Budget d p q) (hp : 62 ≤ p) (hl : Fiber.linked os)
    (hn : os.length ≤ 5176) :
    (F) os ≤ 4508/2^40 := by
  obtain ⟨hh,hf⟩ := Frontier.linked_profile (n := n) os hl
  have he := Frontier.limit bits t d rows os (r := 4508/2^40) H hp hh
    (Frontier.monotone _ hf (by decide : 0 ≤ 1865) (by decide : 0 ≤ 2252))
    Frontier.plan55 hn (by decide) (by decide +kernel)
  push_cast at he
  exact he

/-- Accumulate charges strictly after an initial block of m instructions. -/
def later (m : ℕ) (z : Price) : List Op → ℝ
  | [] => 0
  | a::l => if l.length < m then 0 else later m z l + z l a

theorem cut {m : ℕ} {z : Price} (h : os.length ≤ m) : later m z os = 0 := by
  cases os with
  | nil => rfl
  | cons o os => rw [later,ite_eq_left (Nat.lt_of_succ_le h)]

theorem surplus {c : ℝ} (z : Price) (H : Hybrid.Budget d p q) (hp : 62 ≤ p)
    (hl : Fiber.linked os) (h : upper bits t d rows z c) :
    (F) os ≤ 4508/2^40 + (os.length-5176 : ℕ) * c + later 5176 z os := by
  induction os with
  | nil =>
    simpa only [List.length_nil,Nat.zero_sub,Nat.cast_zero,zero_mul,add_zero,later] using
      link_credit bits t d rows [] H hp hl (by decide)
  | cons o os ih =>
    by_cases hc : os.length < 5176
    · have hx : (o::os).length ≤ 5176 := Nat.succ_le_of_lt hc
      rw [cut _ hx,Nat.sub_eq_zero_of_le hx,Nat.cast_zero,zero_mul,add_zero,add_zero]
      exact link_credit bits t d rows _ H hp hl hx
    refine (h os o).trans ((add_le_add (add_le_add (ih hl.2) le_rfl) le_rfl).trans ?_)
    rw [later,ite_eq_right hc,List.length_cons,show os.length+1-5176 = os.length-5176+1 by omega,
      Nat.cast_succ,add_mul,one_mul]
    exact le_of_eq (by ac_rfl)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
