module
public import FormalProof4FHE.HasteBoots.HayateRustMonomial

@[expose] public section
/-!
# Digit queries for the virtual monomial

The opening tables duplicate each half. Multiplying the lower branch
by the selected public matrix and zeroing the upper branch recovers
exactly one half of the original query. Both groups are added with
the same radix weights.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDigit

open HayateAtomic (F V)
open HayateMatrix (Table Point Certificate)
open HayateTransform (Index)
open HayateGate (Padded)
open Protocol13NoPowSecurity (GoldPbsInstance)
open MatrixFold (Cube)
open FlatMatrixFold (index)
open HayateRustCyclic (Half read_round)
open AccumulatorPackedQueries (whole coordinate whole_fold fold_add)
open HayatePackedSource (Cells position compile)
open HayatePackedOrder (rounds large)
open HayatePackedColumns (joined digit)
open HayateAffine (transform)
open HayateProjection (halves)
open HayatePackedRotation (left)
open HayateRustFactor (value transformed main_lane compiled)
open HayateRustFactorTables (coefficient)
open HayateRustCertificate (FromOpening certificate)
open HayateGeometry (Rotation)
open HayateGeometryPlans (maps)
open HayateLocations (Version count)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source)
open HayateDeferredStages (Valid stages)
open HayateRustLanes (Served)
open WhirBatchFold (Bank)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 460000
set_option maxRecDepth 19000

variable {n k : ℕ} {v : Version}

def project (h : Half) (b : Bool) : Half := fun t => if t then 0 else h b
def halfQuery (c : Point 7) (q : Point 10) (h : Half) (b : Bool) :=
  whole c q (project h b)

def byte (v : Version) (g : Fin k) (j : Fin 8) : Cells (count v k) 18 18 :=
  rounds fun b r => transform (digit v g r b j)
def output (v : Version) (g : Fin k) : Cells (count v k) 18 18 :=
  rounds fun b r => transform (joined v g r b)
def power (j : Fin 8) : F := ((256 : ℕ) : F)^j.val

def folding (p : Point n) : Table n →ₗ[F] V where
  toFun := p.fold
  map_add' := fold_add p
  map_smul' x a := by
    rw [AccumulatorShiftQueries.fold_eq_weighted,AccumulatorShiftQueries.fold_eq_weighted,
      RingHom.id_apply,Finset.smul_sum]
    simp only [Pi.smul_apply,Matrix.mulVec_smul]
theorem joined_byte (g : Fin k) (a : Bank F (count v k)) :
    (compile (output v g)).table a =
      ∑ j : Fin 8, power j • (compile (byte v g j)).table a := by
  funext z l
  simp only [Finset.sum_apply,Pi.smul_apply,compiled,byte,output]
  obtain ⟨⟨b,r,i⟩,hz⟩ := large.surjective (position z l)
  rw [← hz]
  have coefs : (fun i => value 18 a (joined v g r b i)) =
      ∑ j : Fin 8, power j • (fun i => value 18 a (digit v g r b j i)) := by
    funext i
    simp only [joined,power,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  simp only [HayatePackedOrder.row,transformed,coefs,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem single_byte (g : Fin k) (a : Bank F (count v k))
    (c : Point 7) (q : Point 10) (h : Half) (j : Fin 8) :
    (whole c q h).fold ((compile (byte v g j)).table a) =
      (halfQuery c q h false).fold ((compile (left v g (halves (false,j)))).table a) +
      (halfQuery c q h true).fold ((compile (left v g (halves (true,j)))).table a) := by
  have eq (b t : Bool) (r : Cube 10) (i : Cube 7) :
      (compile (left v g (halves (b,j)))).table a (coordinate i r t) =
      (compile (byte v g j)).table a (coordinate i r b) := by
    funext l
    rw [left,byte,read_round,read_round,Equiv.symm_apply_apply]
  simp only [halfQuery,whole_fold,eq,project,Bool.false_eq_true,ite_false,ite_true,
    Matrix.zero_mulVec,add_zero]

def reconstruct (answers : Bool → Fin 8 → V) : V :=
  ∑ j : Fin 8, power j • (answers false j + answers true j)

theorem output_value (g : Fin k) (a : Bank F (count v k))
    (c : Point 7) (q : Point 10) (h : Half) :
    (whole c q h).fold ((compile (output v g)).table a) =
      reconstruct fun b j =>
        (halfQuery c q h b).fold ((compile (left v g (halves (b,j)))).table a) := by
  change folding _ _ = _
  rw [joined_byte,map_sum,reconstruct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (power j • ·) (single_byte g a c q h j)
variable {p : Plan (count v k)} {u : Source p} {ok : Valid u true}
    (g : Fin k) (c : Point 7) (q : Point 10) (h : Half)

def Supplied (v : Version) {p : Plan (count v k)} {u : Source p}
    (ok : Valid u true) (answers : Bool → Fin 8 → V) :=
  ∀ b j, Served u ok true (coefficient true v g.val (halves (b,j)).val)
    (halfQuery c q h b) (answers b j)

theorem provided {answers : Bool → Fin 8 → V}
    (shape : Rotation v k p) (layout : u.layout = some (maps v k p))
    (paid : Supplied g c q h v ok answers) (l : Fin 8) :
    FromOpening ((stages u ok).request 18) 18 (reconstruct answers l)
      (fun a => (whole c q h).fold ((compile (output v g)).table a) l) := by
  simp only [output_value,reconstruct,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  apply FromOpening.sum
  intro j _
  apply FromOpening.scale
  exact (main_lane ok layout (HayateRustFactorTables.left shape g (halves (false,j)))
    (paid false j) l).add (main_lane ok layout
      (HayateRustFactorTables.left shape g (halves (true,j))) (paid true j) l)

theorem fused_target (a : Bank F (count .fused k)) :
    (whole c q h).fold ((compile (HayatePackedFused.target g)).table a) =
      (whole c q h).fold ((compile (HayatePackedFused.left g)).table a) +
      (whole c q h).fold ((compile (output .fused g)).table a) := by
  rw [← fold_add]
  apply congrArg (whole c q h).fold
  funext z l
  simp only [compiled,Pi.add_apply]
  obtain ⟨⟨b,r,i⟩,hz⟩ := large.surjective (position z l)
  rw [← hz]
  simp only [HayatePackedFused.target,HayatePackedFused.left,output,HayatePackedOrder.row,map_add]
open HayateHadamard (Factor)
open HayateRustMonomial (publicValue fused_public)

variable {plan16 : Plan (count .fused k)}
    {src : Source plan16} {valid : Valid src true}
    {answers : Factor 1 → V} {digits : Bool → Fin 8 → V}

def record (st : GoldPbsInstance) (c : Point 7) (q : Point 10) (h : Half)
    (digits : Bool → Fin 8 → V) (answers : Factor 1 → V) :=
  (∀ j, answers (.inr j) = publicValue false st c q h) ∧
  answers (.inl none) = answers (.inl (some 0)) + reconstruct digits

theorem linked (st : GoldPbsInstance) (shape : Rotation .fused k plan16)
    (layout : src.layout = some (maps .fused k plan16))
    (read : Served src valid true (20*g.val+17) (whole c q h) (answers (.inl (some 0))))
    (paid : Supplied g c q h .fused valid digits)
    (facts : record st c q h digits answers) (j : Factor 1) :
    Nonempty (Certificate (HayatePackedFused.tables g st j)
      ((stages src valid).request 18) (whole c q h) (answers j)) := by
  have base := main_lane valid layout (HayateRustCyclic.placed_ntt g shape) read
  rcases j with (j|j)
  · cases j
    case some j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact certificate base
    case none =>
      apply certificate
      intro l
      apply ((base l).add (provided g c q h shape layout paid l)).congr
      · rw [facts.2];rfl
      intro a
      exact congrFun (fused_target g c q h a).symm l
  · apply certificate
    intro l
    apply (FromOpening.fixed (answers (.inr j) l)).congr rfl
    intro a
    rw [facts.1 j]
    exact congrFun (fused_public st c q h a).symm l
end
end FormalProof4FHE.HasteBoots.HayateRustDigit
