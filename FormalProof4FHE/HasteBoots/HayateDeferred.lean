module
public import FormalProof4FHE.HasteBoots.HayatePost

@[expose] public section
/-!
# One adaptive classical verifier read after a quantum computation

Move a copy of the old address into the work register. A
permutation puts a function of the full old outcome on the query
port. An additive query into a clean tape then realizes precisely
the joint law of that outcome and its requested answer.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferred

open HayateClean (Work)
open HayateProfiles (Tape)
open HayateRandomTape (Table)
open HayateReversible (Circuit probability run)
open HayateCarry (finish enlarge)
open HayateXor (Action answer)
open HayateWave (mass cut)
open HayatePost (extend moved attached)
open HayateAverage (mean)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

abbrev More (D X R : Type) := ((D ⊕ X) × Tape) × R
abbrev Space (D X R : Type) := Work D X (More D X R)

variable {D X R : Type}

def add : Action D X (More D X R) := fun _ y =>
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight y)) (Equiv.refl _)

def read (z : Space D X R) : Work D X R × Tape := ((z.2.1.1,z.2.2),z.2.1.2)

variable [DecidableEq D] [DecidableEq X] (base : D ⊕ X) (s : Work D X R → D ⊕ X)

def route : Equiv.Perm (Space D X R) where
  toFun z := (Equiv.swap base (s (z.1,z.2.2)) z.2.1.1,(z.1,z.2.1.2),z.2.2)
  invFun z := (z.2.1.1,(Equiv.swap base (s (z.2.1.1,z.2.2)) z.1,z.2.1.2),z.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem recover (t : Table D X) (z : Work D X R) :
    read (answer add t (route base s (z.1,(base,0),z.2))) = (z,t (s z)) := by
  simp [read,answer,route,add]

variable [Fintype D] [Fintype X] [Fintype R] [DecidableEq R] (p : Circuit D X R) (q : ℕ)

def next : Circuit D X (More D X R) :=
  extend (finish (enlarge p (base,(0 : Tape))) (route base s) q) q add

theorem state (t : Table D X) (e : Work D X R × Tape → Prop) :
    mass (cut (fun z => e (read z)) (run (next base s p q) t (q+1))) =
      mass (cut (fun z => e (z,t (s z))) (run p t q)) := by
  rw [next,HayatePost.last,HayateCarry.last,HayateCarry.exact,moved,moved,attached]
  simp only [recover]

theorem joint (e : Table D X → Work D X R × Tape → Prop) :
    probability (next base s p q) (q+1) (fun t z => e t (read z)) =
      probability p q (fun t z => e t (z,t (s z))) :=
  congrArg mean (funext fun t => state base s p q t (e t))

end
end FormalProof4FHE.HasteBoots.HayateDeferred
