module
public import FormalProof4FHE.HasteBoots.HayateWideProgram

@[expose] public section
/-! Use one blank response register to implement general reversible
actions. The two additive calls uncompute that register exactly. -/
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


abbrev Action (D X Y R : Type) := D ⊕ X → Y → Equiv.Perm R

def answer (g : Action D X Y R) (t : Oracle D X Y) : Equiv.Perm (Work D X R) where
  toFun z := (z.1,g z.1 (t z.1) z.2)
  invFun z := (z.1,(g z.1 (t z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def keep (z : Registers D X Y R) : Work D X R := (z.1.1,z.2)

def turn (D X Y R : Type) : Registers D X Y R ≃ Y × Work D X R where
  toFun z := (z.1.2,keep z)
  invFun z := ((z.2.1,z.1),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [AddCommGroup Y] [DecidableEq Y]

def prepare (Y : Type) [AddCommGroup Y] [DecidableEq Y] (v : Wave (Work D X R)) :=
  attach (0 : Y) v ∘ (turn D X Y R)

def process (g : Action D X Y R) : Equiv.Perm (Registers D X Y R) where
  toFun z := ((z.1.1,-z.1.2),g z.1.1 z.1.2 z.2)
  invFun z := ((z.1.1,-z.1.2),(g z.1.1 (-z.1.2)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem query (g : Action D X Y R) (t : Oracle D X Y) (v : Wave (Work D X R)) :
    ((prepare Y v ∘ (response t).symm) ∘ (process g).symm) ∘ (response t).symm =
      prepare Y (v ∘ (answer g t).symm) := by
  funext z
  obtain ⟨⟨a,u⟩,r⟩ := z
  change (if -(u - t a) - t a = 0 then v (a,(g a (-(u - t a))).symm r) else 0) =
    (if u = 0 then v (a,(g a (t a)).symm r) else 0)
  rw [neg_sub,sub_right_comm,sub_self,zero_sub]
  by_cases hz : u = 0 <;> simp [hz]

variable [Fintype D] [Fintype X] [Fintype Y] [Fintype R]

theorem norm (v : Wave (Work D X R)) : mass (prepare Y v) = mass v := by
  refine Eq.trans ?_ (total_at (0 : Y) v)
  exact Equiv.sum_comp (turn D X Y R) (fun i => ‖attach 0 v i‖^2)

theorem event (e : Work D X R → Prop) (v : Wave (Work D X R)) :
    mass (cut (fun z => e (keep z)) (prepare Y v)) = mass (cut e v) := by
  rw [← norm (Y := Y) (cut e v)]
  congr 1
  funext z
  change (if e (keep z) then (if z.1.2 = 0 then v (keep z) else 0) else 0) =
    (if z.1.2 = 0 then (if e (keep z) then v (keep z) else 0) else 0)
  by_cases hz : z.1.2 = 0 <;> simp [hz]

variable [DecidableEq D] [DecidableEq X] [DecidableEq R]

def privateOp (Y : Type) [Fintype Y] [DecidableEq Y] (a : Op (Work D X R)) :
    Op (Registers D X Y R) := transport (turn D X Y R) (extend Y a)

theorem apply (a : Op (Work D X R)) (v : Wave (Work D X R)) :
    (privateOp Y a).matrix *ᵥ prepare Y v = prepare Y (a.matrix *ᵥ v) := by
  rw [privateOp,prepare,HayateClean.move,operate_at]
  rfl

end Reversible

end
end FormalProof4FHE.HasteBoots.HayateWide
