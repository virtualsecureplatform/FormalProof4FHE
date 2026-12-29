module
public import FormalProof4FHE.HasteBoots.HayateSumcheck

@[expose] public section
/-!
# The ordered shift equation

Index zero is the out-of-domain reply. Every subsequent position
corresponds to one original draw, so a repeated draw receives another
power of γ. The exception is taken over the destination list before
γ is known.
-/
namespace FormalProof4FHE.HasteBoots.HayateShift

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates HayateChecks HayateSumcheck
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine trap)
open WhirBooleanRows (table)
open HayateQuantumFold (scalar)
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {t d : ℕ}

structure Points (t : ℕ) where
  point : Fin (t+1) → K
  answer : Fin (t+1) → K

namespace Points
variable (q : Points t) (c : Claim)

def shifted (d : ℕ) (g : K) : Claim :=
  ⟨fun j => c.weights j + ∑ i, g^((i : Fin (t+1)).val+1) * table (q.point i) d j,
    c.sigma + ∑ i, g^((i : Fin (t+1)).val+1) * q.answer i⟩

def gaps (d : ℕ) (p : K[X]) : Fin (t+1+1) → K :=
  Fin.cons (dot (2^d) (row d p) c.weights - c.sigma)
    (fun i => p.eval (q.point i) - q.answer i)

theorem equation (p : K[X]) (hp : p.natDegree < 2^d) (g : K) :
    combine (q.gaps c d p) g =
      dot (2^d) (row d p) (q.shifted c d g).weights - (q.shifted c d g).sigma := by
  have atPoint (i : Fin (t+1)) : p.eval (q.point i) =
      dot (2^d) (row d p) (table (q.point i) d) :=
    (evaluate p hp _).symm
  rw [gaps, WhirAuxLinear.head]
  simp only [atPoint, shifted, dot, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, mul_sum]
  have h : (∑ i : Fin (t+1), ∑ j ∈ range (2^d),
      g^(i.val+1) * (row d p j * table (q.point i) d j)) =
      ∑ j ∈ range (2^d), ∑ i : Fin (t+1),
        row d p j * (g^(i.val+1) * table (q.point i) d j) := by
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [h]
  abel

def risk (s : Book d) := s.anyBad (fun p => trap (q.gaps c d p))

theorem count (s : Book d) :
    (univ.filter (q.risk c s)).card ≤ 2^35 * (t+1) :=
  s.anyBad_count _ _ (fun _ _ => WhirAuxLinear.count _)

def test (s : Book d) (small : t ≤ 576) : Test :=
  Test.field _ ((q.count c s).trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right small 1)).trans
    (by decide)))

theorem unshift {s : Book d} {p : K[X]} (hp : p ∈ s.list) {raw : Tape} {log : Log}
    (safe : Safe log) (seen : log raw (draw (q.risk c s)))
    (ok : (q.shifted c d (scalar raw)).correct d (row d p)) :
    c.correct d (row d p) ∧ ∀ i, p.eval (q.point i) = q.answer i := by
  have clean : ¬ trap (q.gaps c d p) (scalar raw) :=
    fun e => safe.scalar seen ⟨p,hp,e⟩
  have eq := WhirAuxLinear.recover _ _ clean
    ((q.equation c p (s.degree p hp) _).trans (sub_eq_zero.mpr ok))
  refine ⟨sub_eq_zero.mp (eq 0), fun i => ?_⟩
  have h := eq i.succ
  rw [gaps, Fin.cons_succ] at h
  exact sub_eq_zero.mp h

end Points

def ood (s : Book d) (small : d ≤ 18) : Test :=
  Test.field s.clash (by
    have h := s.clash_count
    have le := Nat.mul_le_mul_right (((2:ℕ)^35)^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    omega)

end
end FormalProof4FHE.HasteBoots.HayateShift
