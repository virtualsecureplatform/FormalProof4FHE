module
public import FormalProof4FHE.TFHE.PBSAngleCountJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Sieve (upper later Price collision phase best)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

variable {m : ℕ} {b c : ℝ}

theorem cut_bound (z : Price)
    (hb : ∀ l : List Op, Fiber.linked l → l.length ≤ m → (F) l ≤ b)
    (hl : Fiber.linked os) (h : upper bits t d rows z c) :
    (F) os ≤ b + (os.length-m : ℕ) * c + later m z os := by
  induction os with
  | nil =>
    simpa only [List.length_nil,Nat.zero_sub,Nat.cast_zero,zero_mul,add_zero,Sieve.later] using
      hb [] hl (Nat.zero_le _)
  | cons o os ih =>
    by_cases hc : os.length < m
    · have hx : (o::os).length ≤ m := Nat.succ_le_of_lt hc
      rw [Sieve.cut _ hx,Nat.sub_eq_zero_of_le hx,Nat.cast_zero,zero_mul,add_zero,add_zero]
      exact hb _ hl hx
    refine (h os o).trans ((add_le_add (add_le_add (ih hl.2) le_rfl) le_rfl).trans ?_)
    rw [Sieve.later,ite_eq_right hc,List.length_cons,show os.length+1-m = os.length-m+1 by omega,
      Nat.cast_succ,add_mul,one_mul]
    exact le_of_eq (by ac_rfl)

theorem through (hd : 42 ≤ d) (hu : d ≤ 82) (hl : Fiber.linked os)
    (hg : os.length ≤ 5196) : (F) os ≤ os.length * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hd hu os)).trans (per82 bits rows t os hl hg)

theorem apply_cut (z : Price)
    (hd : 42 ≤ d) (hu : d ≤ 69) (hl : Fiber.linked os)
    (h : upper bits t d rows z (1/2^41)) (hm : m ≤ 5196) {a : ℕ} (ha : a ≤ m)
    (hb : ∀ l : List Op, Fiber.linked l → l.length ≤ m → (F) l ≤ a * (1/2^40))
    (hc : later m z os ≤ ((os.length-m:ℕ)+2*(m-a):ℕ) * (1/2^41)) :
    (F) os ≤ os.length * (1/2^40) := by
  rcases le_total os.length m with hx|hx
  · exact through bits t d rows os hd (by omega) hl (hx.trans hm)
  refine (cut_bound bits t d rows os z hb hl h).trans ?_
  push_cast [Nat.cast_sub hx,Nat.cast_sub ha] at hc ⊢
  linarith only [hc]

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
