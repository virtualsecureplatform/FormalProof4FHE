module
public import FormalProof4FHE.HasteBoots.HayateWideCarry

@[expose] public section
/-! Any deterministic choice of the next query is allowed. Preserve
the joint law of the old output and the new response for each fixed table. -/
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
namespace Post
open HayatePost (moved attached)

abbrev More (D X Y R : Type) := ((D ⊕ X) × Y) × R
abbrev Space (D X Y R : Type) := Work D X (More D X Y R)

variable [AddCommGroup Y]

def add : Action D X Y (More D X Y R) := fun _ y =>
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight y)) (Equiv.refl _)

def read (z : Space D X Y R) : Work D X R × Y := ((z.2.1.1,z.2.2),z.2.1.2)

variable [DecidableEq D] [DecidableEq X] (base : D ⊕ X) (s : Work D X R → D ⊕ X)

def route : Equiv.Perm (Space D X Y R) where
  toFun z := (Equiv.swap base (s (z.1,z.2.2)) z.2.1.1,(z.1,z.2.1.2),z.2.2)
  invFun z := (z.2.1.1,(Equiv.swap base (s (z.2.1.1,z.2.2)) z.1,z.2.1.2),z.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem recover (t : Oracle D X Y) (z : Work D X R) :
    read (answer add t (route base s (z.1,(base,0),z.2))) = (z,t (s z)) := by
  simp [read,answer,route,add]

variable [Fintype Y] [DecidableEq Y] [Fintype D] [Fintype X] [Fintype R] [DecidableEq R] (p : Circuit D X Y R) (q : ℕ)

def next : Circuit D X Y (More D X Y R) :=
  appendCall (finish (enlarge p (base,(0 : Y))) (route base s) q) q add

theorem state (t : Oracle D X Y) (e : Work D X R × Y → Prop) :
    mass (cut (fun z => e (read z)) (run (next base s p q) t (q+1))) =
      mass (cut (fun z => e (z,t (s z))) (run p t q)) := by
  rw [next,appended,last,exact,moved,moved,attached]
  simp only [recover]


end Post

end Reversible

end
end FormalProof4FHE.HasteBoots.HayateWide
