module
public import FormalProof4FHE.HasteBoots.HayateDeferred

@[expose] public section
/-!
# Adaptive classical verification of a measured output

The verifier may keep arbitrary classical state. Every call
sees the same table as the prover. Inactive steps may do local
work or preserve a halted state. A bounded execution can be
appended to the prover circuit without changing the probability
of any event on the table and the final classical state.
-/
namespace FormalProof4FHE.HasteBoots.HayateAfter

open HayateClean (Work)
open HayateProfiles (Tape)
open HayateRandomTape (Table)
open HayateReversible (Circuit probability)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

structure Machine (D X S : Type) where
  ask : ℕ → S → Option (D ⊕ X)
  advance : ℕ → S → Option Tape → S

abbrev Event (D X S : Type) := Table D X → S → Prop

variable {D X R S : Type} (m : Machine D X S) (t : Table D X)

def run (s : S) : ℕ → S
  | 0 => s
  | i+1 =>
    let a := run s i
    m.advance i a ((m.ask i a).map t)

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : Circuit D X R) (q : ℕ) (init : Work D X R → S) (n : ℕ)

def chance (e : Event D X S) :=
  probability p q (fun f z => e f (run m f (init z) n))

def Realized :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (u : Circuit D X V)
    (out : Work D X V → S), ∀ e : Event D X S,
    probability u (q+n) (fun f z => e f (out z)) = chance m p q init n e

theorem realizes [Nonempty D] : Realized m p q init n := by
  let base : D ⊕ X := Sum.inl (Classical.arbitrary D)
  induction n with
  | zero => exact ⟨R,_,_,p,init,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨V,hV,dV,u,out,h⟩ := ih
    let s : Work D X V → D ⊕ X := fun z => (m.ask i (out z)).getD base
    let next := HayateDeferred.next base s u (q+i)
    let result : Work D X V × Tape → S := fun y =>
      m.advance i (out y.1) ((m.ask i (out y.1)).map fun _ => y.2)
    refine ⟨_,_,_,next,fun z => result (HayateDeferred.read z),?_⟩
    intro e
    have eq := HayateDeferred.joint base s u (q+i) (fun f y => e f (result y))
    refine eq.trans ?_
    have prior := h (fun f a => e f (m.advance i a ((m.ask i a).map f)))
    refine Eq.trans ?_ prior
    apply congrArg (probability u (q+i))
    funext f z
    simp only [s,result]
    cases m.ask i (out z) <;> rfl

theorem mono {e g : Event D X S} (h : ∀ f v, e f v → g f v) :
    chance m p q init n e ≤ chance m p q init n g :=
  HayateReversible.mono _ _ (fun f _ => h f _)

end
end FormalProof4FHE.HasteBoots.HayateAfter
