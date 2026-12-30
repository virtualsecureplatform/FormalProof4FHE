module
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdateScale

@[expose] public section
/-! Iteration of each mutable scaling loop gives a pointwise map.
The updated residual retains all other fields. -/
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
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}

namespace Update


variable {α : Type}

def mapped (f : α → α) (xs : List α) (n : ℕ) := (xs.take n).map f ++ xs.drop n

theorem mapped_length (f : α → α) (xs : List α) (n : ℕ) :
    (mapped f xs n).length = xs.length := by
  simp only [mapped,List.length_append,List.length_map,List.length_take,List.length_drop]
  omega

theorem mapped_modify (f : α → α) (xs : List α) (n : ℕ) :
    (mapped f xs n).modify n f = mapped f xs (n+1) := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [mapped]
  | succ n ih =>
    cases xs with
    | nil => simp [mapped]
    | cons x xs =>
      change (f x :: mapped f xs n).modify (n+1) f = f x :: mapped f xs (n+1)
      rw [List.modify_cons,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,ih]

variable (s : Input p) (r : R p)

def ts (n : ℕ) : R p :=
  {r with terms := mapped (scaleTerm (p := p) (s.β none)) r.terms n}

theorem ts_steps (n : ℕ) (le : n ≤ r.terms.length) :
    Path (tensors s r 0) (5*n) (tensors s (ts s r n) n) := by
  induction n with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have lt : n < (ts s r n).terms.length := by
      change n < (mapped _ _ n).length
      rw [mapped_length]
      exact le
    have step := (ih (Nat.le_of_succ_le le)).trans (tensors_step s _ lt)
    have eq : samples s (ts s r n) n = ts s r (n+1) := by
      simp only [samples,ts,mapped_modify]
    rw [eq] at step
    rw [Nat.mul_succ]
    exact step

def scaled_tensors : R p := {r with terms := r.terms.map (Tensor.rescale (s.β none))}

theorem scale_tensors :
    Path (tensors s r 0) (5*r.terms.length+2) (frame s (scaled_tensors s r) 10) := by
  have run := ts_steps s r _ le_rfl
  have eq : scaleTerm (p := p) (s.β none) = Tensor.rescale (s.β none) := by
    funext v
    simp only [scaleTerm,Tensor.rescale,mul_comm]
  have last := tensors_done s (scaled_tensors s r)
  have size : (scaled_tensors s r).terms.length = r.terms.length := List.length_map _
  rw [size] at last
  have done : ts s r r.terms.length = scaled_tensors s r := by
    simp only [ts,mapped,eq,List.take_length,List.drop_length,List.append_nil,scaled_tensors]
  rw [done] at run
  exact run.trans last


def us (n : ℕ) : R p :=
  {r with powers := mapped (scalePower (s.β none)) r.powers n}

theorem us_steps (n : ℕ) (le : n ≤ r.powers.length) :
    Path (powers s r 0) (5*n) (powers s (us s r n) n) := by
  induction n with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have lt : n < (us s r n).powers.length := by
      change n < (mapped _ _ n).length
      rw [mapped_length]
      exact le
    have step := (ih (Nat.le_of_succ_le le)).trans (powers_step s _ lt)
    have eq : progressions s (us s r n) n = us s r (n+1) := by
      simp only [progressions,us,mapped_modify]
    rw [eq] at step
    rw [Nat.mul_succ]
    exact step

def scaled_powers : R p := {r with powers := r.powers.map (Power.rescale (s.β none))}

theorem scale_powers :
    Path (powers s r 0) (5*r.powers.length+2) (frame s (scaled_powers s r) 43) := by
  have run := us_steps s r _ le_rfl
  have eq : scalePower (s.β none) = Power.rescale (s.β none) := by
    funext v
    simp only [scalePower,Power.rescale,mul_comm]
  have last := powers_done s (scaled_powers s r)
  have size : (scaled_powers s r).powers.length = r.powers.length := List.length_map _
  rw [size] at last
  have done : us s r r.powers.length = scaled_powers s r := by
    simp only [us,mapped,eq,List.take_length,List.drop_length,List.append_nil,scaled_powers]
  rw [done] at run
  exact run.trans last

end Update

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
