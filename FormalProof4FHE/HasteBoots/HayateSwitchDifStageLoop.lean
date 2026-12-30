module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageExit

@[expose] public section
/-! Induction over the requested number of top stages. Every
round consumes one range element and preserves the total vector
length. The bound on executed blocks is used only as fuel. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top

attribute [local irreducible] Machine.run

def entry (d c a t e : ℕ) (v : Row) :=
  state (c*2^d) (2^d) a t e (generator d) v

variable {r c a t e : ℕ}


theorem one (h : Limits (r+1) (d+1) c a) (lt : e < t)
    (v : Row) (pad : Zeros a (2^(d+1)) c v) :
    ∃ k ≤ 38, ∃ u,
      Path (entry (d+1) c a t e v) k
        (entry d (c*2) (min a (2^d)) t (e+1) u) ∧
      Zeros (min a (2^d)) (2^d) (c*2) u ∧ Pass d c (generator (d+1)) v u := by
  let q : Round := ⟨t,e,c,2^d,a,generator (d+1)⟩
  have deep : 6 ≤ d := by have := h.depth; omega
  have large : 64 ≤ q.h := Nat.pow_le_pow_right (by decide : 0 < 2) deep
  have len : 2^(d+1) = 2^d+2^d := by rw [pow_succ,Nat.mul_two]
  have init : q.initial v = entry (d+1) c a t e v := by
    unfold entry
    rw [len]
    rfl
  have square := Dif.square (d := d) (by omega) (by have := h.bound; omega)
  have final : q.final v = entry d (c*2) (min a (2^d)) t (e+1) (q.output v) := by
    unfold Round.final entry
    rw [show q.total = c*2*2^d by rw [mul_assoc c,← pow_succ',len]; rfl,
      show q.w^2 = generator d from square]
  rw [len] at pad
  have run : ∃ k ≤ 38, Path (q.initial v) k (q.final v) := by
    by_cases many : 4 ≤ c
    · exact ⟨13,by decide,q.many v lt large many pad⟩
    have few := h.tiled (by omega)
    have room : a < 2^64 := by have := h.rate; have := h.room; omega
    exact ⟨16+c*11,by omega,q.few v lt large (lt_of_not_ge many) few.2 room pad⟩
  obtain ⟨k,le,step⟩ := run
  rw [init,final] at step
  exact ⟨k,le,q.output v,step,Parallel.zeros_next _ pad,pass_done d c _ _⟩

def fuel (r : ℕ) := r*38+8

theorem loop (h : Limits r d c a) (time : e+r = t) (v : Row) (pad : Zeros a (2^d) c v) :
    Total (entry d c a t e v) (fuel r) (Exit.post d c v) := by
  induction r generalizing d c a e v with
  | zero =>
    have many : 1 < c := by
      have p := h.positive
      have t := h.split
      omega
    rw [Nat.add_zero] at time
    subst e
    exact Exit.run d c a t v many (by have := h.depth; omega) h.bound
  | succ r ih =>
    cases d with
    | zero => have := h.depth; omega
    | succ d =>
      obtain ⟨k,hk,u,step,hu,layer⟩ := one h (show e < t by omega) v pad
      have tail := ih h.smaller (show e+1+r = t by omega) u hu
      have done := tail.after step (m := fuel (r+1)) (by unfold fuel; omega)
      intro b
      obtain ⟨x,z,run,hx,post⟩ := done b
      refine ⟨x,z,run,?_,?_⟩
      · rw [hx,mul_assoc c,← pow_succ']
      have sq := Dif.square (d := d) (by have := h.depth; omega) (by have := h.bound; omega)
      rw [← sq] at post
      exact post.peel layer

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
