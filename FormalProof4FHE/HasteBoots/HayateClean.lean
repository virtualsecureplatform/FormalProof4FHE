module
public import FormalProof4FHE.HasteBoots.HayateXof

@[expose] public section
/-!
# A clean temporary tape

A private operation on the address and the user's register
preserves the subspace in which the temporary tape is zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateClean

open HayateProfiles (Tape)
open HayateMixed (Registers)
open HayateWave (Wave mass amp cut)
open HayateTwoOracles (Op)
open HayateWorkspace (extend)
open Matrix Finset
open scoped Classical Kronecker Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

abbrev Work (D X R : Type) := (D ⊕ X) × R

variable {V D X R C : Type}

def attach [DecidableEq C] (c : C) (v : Wave V) : Wave (C × V) :=
  fun z => if z.1 = c then v z.2 else 0

def zero (v : Wave V) : Wave (Tape × V) := attach 0 v

def keep (z : Registers D X R) : Work D X R := (z.1.1,z.2)

def turn (D X R : Type) : Registers D X R ≃ Tape × Work D X R where
  toFun z := (z.1.2,keep z)
  invFun z := ((z.2.1,z.1),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def prepare (v : Wave (Work D X R)) := zero v ∘ (turn D X R)

variable [Fintype V]

section
variable [Fintype C] [DecidableEq C]

theorem total_at (c : C) (v : Wave V) : mass (attach c v) = mass v := by
  rw [mass,Fintype.sum_prod_type,sum_eq_single c]
  · simp only [attach,ite_true,mass]
  · intro a _ ne
    simp [attach,ne]
  simp

theorem operate_at [DecidableEq V] (c : C) (a : Op V) (v : Wave V) :
    (extend C a).matrix *ᵥ attach c v = attach c (a.matrix *ᵥ v) := by
  funext z
  rw [extend,mulVec,dotProduct,Fintype.sum_prod_type,sum_eq_single z.1]
  · simp only [kroneckerMap_apply,one_apply_eq,one_mul,attach,mulVec,dotProduct]
    by_cases hz : z.1 = c <;> simp [hz]
  · intro w _ ne
    simp [kroneckerMap_apply,Ne.symm ne]
  simp

end

theorem total (v : Wave V) : mass (zero v) = mass v := total_at 0 v

theorem operate [DecidableEq V] (a : Op V) (v : Wave V) :
    (extend Tape a).matrix *ᵥ zero v = zero (a.matrix *ᵥ v) := operate_at 0 a v

variable [Fintype D] [Fintype X] [Fintype R]

theorem norm (v : Wave (Work D X R)) : mass (prepare v) = mass v := by
  refine Eq.trans ?_ (total v)
  exact Equiv.sum_comp (turn D X R) (fun i => ‖zero v i‖^2)

theorem event (e : Work D X R → Prop) (v : Wave (Work D X R)) :
    mass (cut (fun z => e (keep z)) (prepare v)) = mass (cut e v) := by
  rw [← norm (cut e v)]
  congr 1
  funext z
  change (if e (keep z) then (if z.1.2 = 0 then v (keep z) else 0) else 0) =
    (if z.1.2 = 0 then (if e (keep z) then v (keep z) else 0) else 0)
  by_cases hz : z.1.2 = 0 <;> simp [hz]

variable [DecidableEq D] [DecidableEq X] [DecidableEq R]

def transport (e : R ≃ V) [DecidableEq V] (a : Op V) : Op R where
  matrix i j := a.matrix (e i) (e j)
  small := by
    change ‖a.matrix.submatrix e e‖ ≤ 1
    rw [Matrix.l2_opNorm_submatrix_equiv]
    exact a.small

theorem move (e : R ≃ V) [DecidableEq V] (a : Op V) (v : Wave V) :
    (transport e a).matrix *ᵥ (v ∘ e) = (a.matrix *ᵥ v) ∘ e := by
  funext z
  exact Equiv.sum_comp e (fun i => a.matrix (e z) i * v i)

def privateOp (a : Op (Work D X R)) : Op (Registers D X R) :=
  transport (turn D X R) (extend Tape a)

theorem apply (a : Op (Work D X R)) (v : Wave (Work D X R)) :
    (privateOp a).matrix *ᵥ prepare v = prepare (a.matrix *ᵥ v) := by
  funext z
  change _ = zero (a.matrix *ᵥ v) (turn D X R z)
  rw [← operate]
  exact Equiv.sum_comp (turn D X R) (fun i =>
    (extend Tape a).matrix (turn D X R z) i * zero v i)

end
end FormalProof4FHE.HasteBoots.HayateClean
