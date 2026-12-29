module
public import FormalProof4FHE.HasteBoots.HayateTwoOracles
public import QuantumFoundations.Pure.Tensor
public import QuantumFoundations.Oracle.Basis

@[expose] public section
/-!
# A uniform auxiliary register for controlled queries

Adjoining a uniform register preserves norm and every terminal
event that ignores it. A permutation on that unused register has
no effect. Private operations act on the original register.
-/
namespace FormalProof4FHE.HasteBoots.HayateWorkspace

open HayateWave (Wave amp mass cut)
open HayateTwoOracles (Op)
open Matrix Quantum Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

variable (A : Type) {B : Type} [Fintype A] [Fintype B]

def attach (v : Wave B) : Wave (A × B) := fun z => cellAmp A * v z.2

theorem total [Nonempty A] (v : Wave B) : mass (attach A v) = mass v := by
  have pos : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [mass,attach,Fintype.sum_prod_type,norm_mul,mul_pow,norm_cellAmp_sq,
    ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ pos,one_mul]

theorem norm [Nonempty A] (v : Wave B) : amp (attach A v) = amp v := by
  rw [amp,total,amp]

theorem event [Nonempty A] (e : B → Prop) (v : Wave B) :
    mass (cut (fun i => e i.2) (attach A v)) = mass (cut e v) := by
  have h : cut (fun i => e i.2) (attach A v) = attach A (cut e v) := by
    funext i
    simp [cut,attach,mul_ite]
  rw [h,total]

variable [DecidableEq A] [DecidableEq B]

def extend (U : Op B) : Op (A × B) :=
  ⟨(1 : Matrix A A ℂ) ⊗ₖ U.matrix,(l2_opNorm_one_kronecker_le _).trans U.small⟩

theorem apply (U : Op B) (v : Wave B) :
    (extend A U).matrix *ᵥ attach A v = attach A (U.matrix *ᵥ v) := by
  funext z
  rw [extend,mulVec,dotProduct,Fintype.sum_prod_type,sum_eq_single z.1]
  · simp only [kroneckerMap_apply,one_apply_eq,one_mul,attach,mulVec,dotProduct,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  · intro a _ ne
    simp [kroneckerMap_apply,Ne.symm ne]
  simp

variable {A}

def relabel (e : Equiv.Perm A) : Op A :=
  ⟨basisMatrix e,l2_opNorm_le_one_of_mem_unitaryGroup (basisMatrix_perm_mem_unitaryGroup _)⟩

theorem move (e : Equiv.Perm A) (v : Wave A) :
    (relabel e).matrix *ᵥ v = v ∘ e.symm := by
  funext i
  rw [relabel,mulVec,dotProduct,sum_eq_single (e.symm i)]
  · simp
  · intro j _ ne
    have h : i ≠ e j := fun hz => ne ((congrArg e.symm hz).trans (e.symm_apply_apply _)).symm
    simp [h]
  simp

def compose (U V : Op A) : Op A where
  matrix := U.matrix * V.matrix
  small := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) V.small).trans U.small)

theorem comp (U V : Op A) (v : Wave A) :
    (compose U V).matrix *ᵥ v = U.matrix *ᵥ (V.matrix *ᵥ v) := by
  rw [compose,mulVec_mulVec]

end
end FormalProof4FHE.HasteBoots.HayateWorkspace
