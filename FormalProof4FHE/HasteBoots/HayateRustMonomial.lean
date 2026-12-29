module
public import FormalProof4FHE.HasteBoots.HayateRustCyclic
public import FormalProof4FHE.HasteBoots.PublicMonomialEvaluation
public import FormalProof4FHE.HasteBoots.HayatePrefixProduct

@[expose] public section
/-!
# The public monomial in a packed rotation

The low three bits identify a lane. Seven bits index the coefficient
cells, ten index the padded rotation, and the last bit selects the half.
The delta table subtracts one on active rows only.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMonomial

open HayateAtomic (F V)
open HayateMatrix (Table Point Certificate)
open HayateTransform (Index shift)
open HayateGate (Round Padded plan)
open Protocol13NoPowSecurity (GoldPbsInstance)
open MatrixFold (Cube)
open FlatMatrixFold (index)
open PackedSumcheckSubclaim (Query)
open HayateRustCyclic (Half)
open AccumulatorPackedQueries (whole coordinate)
open HayatePackedSource (position compile)
open PublicMonomialEvaluation (packedPowers base loop address)
open NativeNTTRoots (goldilocksMain)
open HayateLocations (count)
open WhirBatchFold (Bank)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

variable {n k : ℕ}

def phase (a : F) (c : Point 7) : V := loop a c.toList (base a 3 7)
def mono (a : F) (u : Cube 7) : V :=
  fun l => a^(2 * (NTTButterfly.reverseIndex 10 (position u l)).val + 1)
theorem power_at (len : n = 7) (a : F)
    (v : Cube n) (u : Cube 7) (loc : (index n v).val = (index 7 u).val) (l : Fin 8) :
    packedPowers a 3 n v l = mono a u l := by
  subst n
  have eq := (index 7).injective (Fin.ext loc)
  subst v
  have e : address 3 7 u l = position u l := by
    apply Fin.ext
    rw [PublicMonomialEvaluation.address_val]
    change l.val + 8*(index 7 u).val = 8*(index 7 u).val + l.val
    omega
  rw [packedPowers,e]
  rfl

theorem phase_fold (a : F) (c : Point 7) :
    phase a c = c.fold (mono a) := by
  rw [phase,Query.fold_eq_list,PublicMonomialEvaluation.loop_eq_fold]
  have len := c.length_toList
  have initial : base a 3 7 = base a 3 c.toList.length := by rw [len]
  rw [initial,← PublicMonomialEvaluation.packedPowers_eq_cells]
  apply congrArg (MatrixFold.foldAll _)
  funext v l
  exact power_at len a v (c.cubeEquiv.symm v)
    (by rw [← Query.index_cubeEquiv c (c.cubeEquiv.symm v),Equiv.apply_symm_apply]) l

def active (d : Bool) (e : ℕ) (c : Point 7) :=
  let row := phase (goldilocksMain ^ e) c
  if d then row - phase 1 c else row

def columns (d : Bool) (e : ℕ) (cell : Cube 7) : V := fun l =>
  let x := shift e (position cell l)
  if d then x - 1 else x

theorem shift_value (e : ℕ) :
    mono (goldilocksMain^e) = columns false e := by
  funext v l
  simp only [mono,columns,Bool.false_eq_true,ite_false,shift,BlindRotationMonomial.powers,
    NTTButterfly.nodes,← pow_mul]
  rw [Nat.mul_comm e]

theorem active_value (d : Bool) (e : ℕ) (c : Point 7) :
    active d e c = c.fold (columns d e) := by
  rw [active,phase_fold,shift_value]
  cases d
  · rfl
  rw [ite_eq_left rfl,phase_fold,← AccumulatorPackedQueries.fold_sub]
  apply congrArg c.fold
  funext v l
  simp [columns,mono]
def atRound (d : Bool) (st : GoldPbsInstance) (c : Point 7) (j : Padded) : V :=
  if w : j.val < 728 then active d (plan st ⟨j.val,w⟩) c else 0

def publicValue (d : Bool) (st : GoldPbsInstance) (c : Point 7)
    (q : Point 10) (h : Half) :=
  let v := q.fold (fun j => atRound d st c (index 10 j))
  h false *ᵥ v + h true *ᵥ v

def table (d : Bool) (st : GoldPbsInstance) (j : Padded) : Table 7 :=
  if w : j.val < 728 then columns d (plan st ⟨j.val,w⟩) else 0

theorem public_fold (d : Bool) (st : GoldPbsInstance) (c : Point 7)
    (q : Point 10) (h : Half) (src : Table 18)
    (rows : ∀ (b : Bool) (j : Cube 10) (i : Cube 7) (l : Fin 8),
      src (coordinate i j b) l = table d st (index 10 j) i l) :
    (whole c q h).fold src = publicValue d st c q h := by
  have row (b : Bool) :
      (fun j => c.fold (fun i => src (coordinate i j b))) =
        (fun j => atRound d st c (index 10 j)) := by
    funext j
    have same : (fun i => src (coordinate i j b)) = table d st (index 10 j) :=
      funext fun i => funext (rows b j i)
    rw [same,table,atRound]
    split
    · exact (active_value _ _ _).symm
    exact c.fold_zero
  rw [AccumulatorPackedQueries.whole_fold,row,row]
  rfl

theorem fused_public (st : GoldPbsInstance) (c : Point 7) (q : Point 10) (h : Half)
    (a : Bank F (count .fused k)) :
    (whole c q h).fold ((compile (HayatePackedFused.right k st)).table a) =
      publicValue false st c q h := by
  apply public_fold
  intro b j i l
  rw [HayatePackedFused.right,HayateRustCyclic.read_round,table]
  split
  · rw [HayateRustCyclic.constant];rfl
  simp [HayateRustFactor.value]
end
end FormalProof4FHE.HasteBoots.HayateRustMonomial
