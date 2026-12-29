module
public import FormalProof4FHE.HasteBoots.HayateChallenge
public import FormalProof4FHE.HasteBoots.HayateCommutation
public import FormalProof4FHE.HasteBoots.HayateOneOracle

@[expose] public section
/-!
# A query to the shared compressed hash table

The visible register consists of the Merkle query input, response
and arbitrary workspace. The comparison is uniform over every
Boolean decision computed from a bounded probe, including the
test for a database collision.
-/
namespace FormalProof4FHE.HasteBoots.HayateSide

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open HayateDatabase (Probe)
open HayateCommutation (Joint Port unit)
open HayateWave (Wave amp cut)
open HayateLayer (Map)
open Matrix Quantum OracleSpec
open scoped Matrix.Norms.L2Operator Kronecker Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

abbrev Visible (X B : Type) := (X × Digest) × B
abbrev Memory (X : Type) := Database X Digest
abbrev Space (X B : Type) := Visible X B × Memory X

variable {I J : Type} [Fintype I] [Fintype J]

theorem perm (e : I ≃ J) (v : Wave J) : amp (v ∘ e) = amp v :=
  congrArg Real.sqrt (Equiv.sum_comp e (fun i => ‖v i‖^2))

variable {X B A : Type} {n t : ℕ}

def turn (X B : Type) : Space X B ≃ Port X × B where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

theorem small (t : ℕ) : ‖unit X B t‖ ≤ 1 :=
  (Matrix.l2_opNorm_kronecker_one_le _).trans (l2_opNorm_truncatedOracle_le_one t)

def action (A : Joint X B) (v : Wave (Space X B)) :=
  (A *ᵥ (v ∘ (turn X B).symm)) ∘ turn X B

def move (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] (t : ℕ) :
    Map (Space X B) where
  apply := action (unit X B t)
  sub v w := by
    have eq : (v-w) ∘ (turn X B).symm = v ∘ (turn X B).symm - w ∘ (turn X B).symm := rfl
    rw [action,eq,mulVec_sub]
    rfl
  small v := by
    rw [action,perm]
    exact (HayateWave.shrink (small _) _).trans_eq (perm _ v)

def projector (B : Type) [DecidableEq B] (p : Memory X → Prop) : Joint X B :=
  labelProjector (fun i : Port X => p i.2) True ⊗ₖ (1 : Matrix B B ℂ)

theorem projects (p : Memory X → Prop) (v : Wave (Port X × B)) :
    projector B p *ᵥ v = cut (fun z => p z.1.2) v := by
  rw [projector,labelProjector,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
  funext i
  by_cases h : p i.1.2 <;> simp [cut,mulVec,dotProduct,Matrix.diagonal_apply,ite_mul,h]

theorem drift_of_norm (p : Memory X → Prop) {δ : ℝ}
    (h : ‖projector B p * unit X B t - unit X B t * projector B p‖ ≤ δ) :
    (move X B t).drift (fun i => p i.2) δ := by
  intro v
  have h' := HayateWave.commute _ _ _ (projects p) (small _) h (v ∘ (turn X B).symm)
  have eq : cut (fun z => p z.1.2) (v ∘ (turn X B).symm) =
      cut (fun z => p z.2) v ∘ (turn X B).symm := rfl
  rw [eq,perm,perm] at h'
  refine le_trans (le_of_eq ?_) h'
  exact perm (turn X B)
    (cut (fun z => p z.1.2) (unit X B t *ᵥ (v ∘ (turn X B).symm)))

def bound : ℝ := 1 / 2^221

theorem positive : 0 ≤ bound := by unfold bound; positivity

theorem drift_large (enc : X ↪ Input) (a : Probe A n) (u : Option A → Prop)
    (ht : t ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40+5) :
    (move X B t).drift (fun i => u (a.label enc i.2)) bound := by
  let : UniformAnswerMeasure (X →ₒ Digest) := UniformAnswerMeasure.ofFiniteNonempty _
  let p := fun D => u (a.label enc D)
  have h := l2_opNorm_labelProjector_kronecker_commutator_truncatedOracle_sq_le_six_mul
    (E := B) p t True
  have le := Database.instability_le_of_eq_imp p (a.label enc)
    (fun _ _ eq => congrArg u eq) t
  have real := ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by finiteness) (a.instability enc t)) le
  have rare := a.numeric_large enc ht hn
  apply drift_of_norm p
  apply le_of_sq_le_sq _ positive
  refine h.trans (le_trans ?_ (le_trans rare ?_))
  · exact mul_le_mul (by norm_num) real ENNReal.toReal_nonneg (by norm_num)
  · unfold bound
    norm_num

theorem drift (enc : X ↪ Input) (a : Probe A n) (u : Option A → Prop)
    (ht : t ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40) :
    (move X B t).drift (fun i => u (a.label enc i.2)) bound :=
  drift_large enc a u ht (by omega)

end
end FormalProof4FHE.HasteBoots.HayateSide
