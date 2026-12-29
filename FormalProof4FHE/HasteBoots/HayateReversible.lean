module
public import FormalProof4FHE.HasteBoots.HayateXor

@[expose] public section
/-!
# Circuits making reversible queries

The address can change between queries. At each query the
permutation of the rest of the register may depend on that
address and its whole response. This includes skipping a query
coherently and reading a chosen number of bytes.
-/
namespace FormalProof4FHE.HasteBoots.HayateReversible

open HayateClean (Work keep prepare privateOp)
open HayateMixed (Registers)
open HayateRandomTape (Table)
open HayateWave (Wave amp mass cut)
open HayateWorkspace (relabel)
open HayateTwoOracles (Op)
open HayateAverage (mean)
open HayateXor (Action process answer)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

structure Circuit (D X R : Type) [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] where
  init : Wave (Work D X R)
  small : amp init ≤ 1
  query : ℕ → Action D X R
  step : ℕ → Op (Work D X R)

abbrev Event (D X R : Type) := Table D X → Work D X R → Prop

variable {D X R : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (p : Circuit D X R) (t : Table D X)

def run : ℕ → Wave (Work D X R)
  | 0 => p.init
  | j+1 => (p.step j).matrix *ᵥ (run j ∘ (answer (p.query j) t).symm)

def probability (q : ℕ) (e : Event D X R) :=
  mean fun u => mass (cut (e u) (run p u q))

def simulate : HayateXof.Circuit D X R where
  init := prepare p.init
  small := by rw [amp,HayateClean.norm]; exact p.small
  step j := if j%2 = 0 then relabel (process (p.query (j/2))) else privateOp (p.step (j/2))

theorem first (j : ℕ) :
    (simulate p).step (2*j) = relabel (process (p.query j)) := by
  change (if 2*j%2 = 0 then relabel (process (p.query (2*j/2))) else _) = _
  rw [ite_eq_left (by omega),show 2*j/2=j by omega]

theorem second (j : ℕ) :
    (simulate p).step (2*j+1) = privateOp (p.step j) := by
  change (if (2*j+1)%2 = 0 then _ else privateOp (p.step ((2*j+1)/2))) = _
  rw [ite_eq_right (by omega),show (2*j+1)/2=j by omega]

theorem exact (q : ℕ) : HayateXof.run (simulate p) t (2*q) = prepare (run p t q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,HayateXof.run,HayateXof.run,ih,first,second,
      HayateWorkspace.move,HayateXor.query,HayateClean.apply,run]

theorem measure (q : ℕ) (e : Event D X R) :
    probability p q e =
      HayateXof.probability (simulate p) (2*q) (fun u z => e u (keep z)) := by
  refine congrArg mean (funext fun u => ?_)
  rw [exact,HayateClean.event]

theorem mono (q : ℕ) {u v : Event D X R} (h : ∀ f i, u f i → v f i) :
    probability p q u ≤ probability p q v :=
  HayateAverage.mono fun f => HayateWave.mono (h f) _

theorem split (q : ℕ) {u : Event D X R} (v w : Event D X R)
    (h : ∀ f i, u f i → v f i ∨ w f i) :
    probability p q u ≤ probability p q v + probability p q w := by
  unfold probability
  rw [← HayateAverage.add]
  exact HayateAverage.mono fun f => (HayateWave.mono (h f) _).trans (HayateWave.split _ _ _)

end
end FormalProof4FHE.HasteBoots.HayateReversible
