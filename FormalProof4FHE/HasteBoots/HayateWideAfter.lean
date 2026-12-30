module
public import FormalProof4FHE.HasteBoots.HayateWideReads

@[expose] public section
/-! The verifier can be executed coherently after the submitted
proof is measured. For each fixed table, every event on the truncated
decision tree has the same mass in both experiments. The classical state
and decoded proofs need no finite cardinality assumption. -/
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

variable {S : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (p : Circuit D X Y R) (q : ℕ)
    (init : Work D X R → Reads (D ⊕ X) Y S) (base : D ⊕ X)


def Realized (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (u : Circuit D X Y V)
    (output : Work D X V → Reads (D ⊕ X) Y S) :=
  ∀ t : Oracle D X Y, ∀ e : Reads (D ⊕ X) Y S → Prop,
    mass (cut (fun z => e (output z)) (run u t (q+n))) =
      mass (cut (fun z => e ((init z).run t base n)) (run p t q))

variable [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem realizes (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (u : Circuit D X Y V)
      (out : Work D X V → Reads (D ⊕ X) Y S), Realized p q init base n u out := by
  induction n with
  | zero => exact ⟨R,_,_,p,init,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨V,hV,dV,u,out,same⟩ := ih
    let s := fun z => (out z).address base
    let put := fun z : Work D X V × Y => (out z.1).advance z.2
    refine ⟨_,_,_,Post.next base s u (q+i),fun z => put (Post.read z),?_⟩
    intro t e
    exact (Post.state base s u (q+i) t (fun z => e (put z))).trans
      (same t (fun w => e (w.advance (t (w.address base)))))

def report (fallback : S) : Reads (D ⊕ X) Y S → S
  | .done value => value
  | .ask _ _ => fallback

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem accepted {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {u : Circuit D X Y V} {out : Work D X V → Reads (D ⊕ X) Y S}
    (same : Realized p q init base n u out) (fallback : S)
    (t : Oracle D X Y) (e : Work D X R → Prop) (good : S → Prop)
    (ok : ∀ z, e z → (init z).cost t ≤ n ∧ good ((init z).result t)) :
    mass (cut e (run p t q)) ≤
      mass (cut (fun z => good (report fallback (out z))) (run u t (q+n))) := by
  rw [same t (fun w => good (report fallback w))]
  refine HayateWave.mono ?_ _
  intro z hz
  obtain ⟨le,h⟩ := ok z hz
  rw [Reads.finished t base _ le]
  exact h

end Reversible

end
end FormalProof4FHE.HasteBoots.HayateWide
