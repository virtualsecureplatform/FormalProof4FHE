module
public import FormalProof4FHE.HasteBoots.HayateWideAppend

@[expose] public section
/-! A deterministic decision tree for verification after the prover's
measurement. Its number of queries may depend on the responses. Any
truncated execution can be appended to the prover with exactly that budget. -/
namespace FormalProof4FHE.HasteBoots.HayateWide

open NativeRootMessage (Digest)
open HayatePurification (Hash)
open HayateWave (Wave amp mass cut)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTwoOracles (Op Program)
open HayateAverage (mean)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {D X Y T R : Type}


inductive Reads (A Y V : Type) where
  | done (v : V)
  | ask (x : A) (next : Y → Reads A Y V)

namespace Reads

variable {A V W : Type} (t : A → Y)

def result : Reads A Y V → V
  | .done v => v
  | .ask x k => (k (t x)).result

def cost : Reads A Y V → ℕ
  | .done _ => 0
  | .ask x k => (k (t x)).cost + 1

def bind (k : V → Reads A Y W) : Reads A Y V → Reads A Y W
  | .done v => k v
  | .ask x f => .ask x fun y => (f y).bind k

@[simp] theorem result_bind (u : Reads A Y V) (k : V → Reads A Y W) :
    (u.bind k).result t = (k (u.result t)).result t := by
  induction u <;> simp [bind,result, *]

@[simp] theorem cost_bind (u : Reads A Y V) (k : V → Reads A Y W) :
    (u.bind k).cost t = u.cost t + (k (u.result t)).cost t := by
  induction u with
  | done => simp [cost,bind,result]
  | ask x f ih => simp only [cost,bind,result,ih]; omega

def address (base : A) : Reads A Y V → A
  | .done _ => base
  | .ask x _ => x

def advance : Reads A Y V → Y → Reads A Y V
  | .done v,_ => .done v
  | .ask _ k,y => k y

def run (base : A) (p : Reads A Y V) : ℕ → Reads A Y V
  | 0 => p
  | j+1 =>
    let s := run base p j
    s.advance (t (s.address base))

theorem invariant (base : A) (p : Reads A Y V) (n : ℕ) :
    (p.run t base n).result t = p.result t ∧ (p.run t base n).cost t = p.cost t - n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [run]
    cases e : p.run t base i <;>
      simp only [e,address,advance,result,cost] at ih ⊢ <;> exact ⟨ih.1,by omega⟩

theorem finished (base : A) (p : Reads A Y V) {n : ℕ} (le : p.cost t ≤ n) :
    p.run t base n = .done (p.result t) := by
  have ih := invariant t base p n
  cases e : p.run t base n with
  | done v =>
    rw [e,result] at ih
    exact congrArg Reads.done ih.1
  | ask a k => rw [e,cost] at ih; omega

end Reads

end
end FormalProof4FHE.HasteBoots.HayateWide
