module
public import FormalProof4FHE.HasteBoots.HayateCarry

@[expose] public section
/-!
# Appending a reversible query

A final permutation before a query is free. The distribution
after one more query can be read as a deterministic permutation
of the old basis distribution for each fixed oracle.
-/
namespace FormalProof4FHE.HasteBoots.HayatePost

open HayateClean (Work)
open HayateWave (Wave mass cut)
open HayateWorkspace (relabel)
open HayateCarry (turn put)
open HayateRandomTape (Table)
open HayateReversible (Circuit run)
open HayateXor (Action answer)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 19500

variable {D X R V C : Type}

theorem moved [Fintype V] (a : Equiv.Perm V) (v : Wave V) (e : V → Prop) :
    mass (cut e (v ∘ a.symm)) = mass (cut (fun i => e (a i)) v) := by
  rw [HayateWave.weight,HayateWave.weight,← Equiv.sum_comp a]
  simp

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

omit [DecidableEq D] [DecidableEq X] [DecidableEq R] in
theorem attached [Fintype C] [DecidableEq C] (c : C)
    (v : Wave (Work D X R)) (e : Work D X (C × R) → Prop) :
    mass (cut e (put c v)) = mass (cut (fun w => e (w.1,c,w.2)) v) := by
  rw [← HayateCarry.total c (cut _ v)]
  congr 1
  funext z
  obtain ⟨x,u,r⟩ := z
  by_cases eq : u = c
  · subst u
    simp [cut,put,turn,HayateClean.attach]
  simp [cut,put,turn,HayateClean.attach,eq]

variable (p : Circuit D X R) (q : ℕ) (g : Action D X R)

def extend : Circuit D X R where
  init := p.init
  small := p.small
  query j := if j = q then g else p.query j
  step j := if j = q then relabel (Equiv.refl _) else p.step j

theorem last (t : Table D X) :
    run (extend p q g) t (q+1) = run p t q ∘ (answer g t).symm := by
  have prev : run (extend p q g) t q = run p t q := by
    apply HayateCarry.equal p t (extend p q g) q rfl
    intro j hj
    simp [extend,hj.ne]
  rw [run,prev]
  simp only [extend,ite_true,HayateWorkspace.move]
  rfl

end
end FormalProof4FHE.HasteBoots.HayatePost
