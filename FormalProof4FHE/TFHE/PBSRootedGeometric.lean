module
public import FormalProof4FHE.TFHE.PBSRootedCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)
variable {p q e b m r : ℕ}

variable {a i : ℕ}

def extra (a e i : ℕ) : ℝ := (2*a-i : ℕ) * (1/2^e)

theorem tail_step (u z x l y : ℝ) (hv : 0 ≤ y) (he : y+z = x)
    {s t : ℝ} (hs : s ≤ l*(u+y)) (ht : t ≤ s + u + (l+1)*z) :
    t ≤ (l+1)*(u+x) := by
  rw [←he]
  linarith only [hv,hs,ht]

theorem gain (hi : i+1 < a) :
    extra a e (i+1) + 1/2^e = extra a e i := by
  rw [extra,extra,show 2*a-i = (2*a-(i+1))+1 by omega,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul]

theorem rollover (hi : i+1 = a) :
    extra a (e+1) 0 + 1/2^e = extra a e i := by
  rw [extra,extra,Nat.sub_zero,show 2*a-i = a+1 by omega,pow_succ]
  push_cast
  ring

theorem geometricWith {c : ℝ} (H : Charge.Fee d c) (hp : Plan a b)
    (hi : i < a) (he : os.length+i+a*e ≤ b) :
    (P).real (F os) ≤ os.length * (c + extra a e i) := by
  induction os generalizing e i with
  | nil => simp [base bits t d rows]
  | cons o ps ih =>
    have ht := prefix_priceWith bits t d rows ps o H hp (e := e) (by omega)
    rw [List.length_cons,Nat.cast_succ] at ht ⊢
    rw [List.length_cons] at he
    by_cases hx : i+1 < a
    · exact tail_step _ _ _ _ _ (by unfold extra;positivity)
        (gain hx) (ih hx (by omega)) ht
    exact tail_step _ _ _ _ _ (by unfold extra;positivity)
      (rollover (show i+1 = a by omega)) (ih (show 0 < a by omega)
        (by rw [Nat.mul_succ];omega)) ht

theorem geometric (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hi : i < a) (he : os.length+i+a*e ≤ b) :
    (P).real (F os) ≤ os.length * (1/2^p + extra a e i) :=
  geometricWith bits t d rows os (Charge.hybrid H) hp hi he
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
