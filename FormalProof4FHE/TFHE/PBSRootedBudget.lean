module
public import FormalProof4FHE.TFHE.PBSRootedGeometric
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

variable {a i g u : ℕ}
local notation "D" => Cone.distinct n os

theorem distinctWith {c : ℝ} (H : Charge.Fee d c) (hp : Plan a b)
    (hi : i < a) (he : (D).length+i+a*e ≤ b) :
    (P).real (F os) ≤ (D).length * (c + extra a e i) :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans
    (geometricWith bits t d rows _ H hp hi he)

theorem distinct (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hi : i < a) (he : (D).length+i+a*e ≤ b) :
    (P).real (F os) ≤ (D).length * (1/2^p + extra a e i) :=
  distinctWith bits t d rows os (Charge.hybrid H) hp hi he

theorem per (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hg : (D).length ≤ g) (hi : i < a) (he : g+i+a*e ≤ b)
    (hu : 1/2^p + (↑(2*a-i:ℕ) : ℚ) * (1/2^e) ≤ 1/2^u) :
    (P).real (F os) ≤ (D).length * (1/2^u) := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  refine (distinct bits t d rows os H hp hi (e := e) (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem joint (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hg : (D).length ≤ g) (hi : i < a) (he : g+i+a*e ≤ b)
    (hu : (g:ℚ)*(1/2^p + (↑(2*a-i:ℕ) : ℚ) * (1/2^e)) ≤ 1/2^u) :
    (P).real (F os) ≤ 1/2^u := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  refine (distinct bits t d rows os H hp hi (e := e) (by omega)).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by unfold extra;positivity)).trans hx

theorem each (H : Hybrid.Budget d p q) (hp : Plan a b)
    (hg : fits n g os) (he : g+a*e ≤ b)
    (hu : 1/2^p + (g:ℚ) * (1/2^e) ≤ 1/2^u) :
    (P).real (F os) ≤ os.length * (1/2^u) := by
  have hx := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hx
  exact (ancestors bits t d rows os H hp hg he).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
