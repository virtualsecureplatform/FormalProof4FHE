module
public import FormalProof4FHE.HasteBoots.HayateWideClean

@[expose] public section
/-! Two additive queries implement one arbitrary address-preserving
reversible use, including the bitwise XOR oracle. Keep the event on the
original response table, even when it can see unused suffixes. -/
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

open HayateClean (Work attach total_at operate_at transport)
open HayateWorkspace (extend relabel)

namespace Reversible


structure Circuit (D X Y R : Type) [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] where
  init : Wave (Work D X R)
  small : amp init ≤ 1
  query : ℕ → Action D X Y R
  step : ℕ → Op (Work D X R)

abbrev Event (D X Y R : Type) := Oracle D X Y → Work D X R → Prop

def xor {n : ℕ} (t : Fin n → InputIndexedOracle.Byte) : Equiv.Perm (Fin n → InputIndexedOracle.Byte) where
  toFun w i := w i ^^^ t i
  invFun w i := w i ^^^ t i
  left_inv w := funext fun i => HayateXor.twice (w i) (t i)
  right_inv w := funext fun i => HayateXor.twice (w i) (t i)

def standard {n : ℕ} : Action D X (Fin n → InputIndexedOracle.Byte) ((Fin n → InputIndexedOracle.Byte) × R) :=
  fun _ t => Equiv.prodCongr (xor t) (Equiv.refl R)

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : Circuit D X Y R) (t : Oracle D X Y)

def run : ℕ → Wave (Work D X R)
  | 0 => p.init
  | j+1 => (p.step j).matrix *ᵥ (run j ∘ (answer (p.query j) t).symm)

variable [Fintype Y]

def probability (q : ℕ) (e : Event D X Y R) :=
  mean fun u => mass (cut (e u) (run p u q))

variable [DecidableEq Y] [AddCommGroup Y]

def simulate : HayateWide.Circuit D X Y R where
  init := prepare Y p.init
  small := by rw [amp,norm]; exact p.small
  step j := if j%2 = 0 then relabel (process (p.query (j/2))) else privateOp Y (p.step (j/2))

theorem first (j : ℕ) :
    (simulate p).step (2*j) = relabel (process (p.query j)) := by
  change (if 2*j%2 = 0 then relabel (process (p.query (2*j/2))) else _) = _
  rw [ite_eq_left (by omega),show 2*j/2=j by omega]

theorem second (j : ℕ) :
    (simulate p).step (2*j+1) = privateOp Y (p.step j) := by
  change (if (2*j+1)%2 = 0 then _ else privateOp Y (p.step ((2*j+1)/2))) = _
  rw [ite_eq_right (by omega),show (2*j+1)/2=j by omega]

theorem exact (q : ℕ) : HayateWide.run (simulate p) t (2*q) = prepare Y (run p t q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,HayateWide.run,HayateWide.run,ih,first,second,
      HayateWorkspace.move,query,apply,run]

theorem measure (q : ℕ) (e : Event D X Y R) :
    probability p q e =
      HayateWide.probability (simulate p) (2*q) (fun u z => e u (keep z)) := by
  refine congrArg mean (funext fun u => ?_)
  rw [exact,event]

end Reversible

end
end FormalProof4FHE.HasteBoots.HayateWide
