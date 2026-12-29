module
public import FormalProof4FHE.HasteBoots.HayatePurification

@[expose] public section
/-!
# Intertwining a real hash call with a compressed one

The same digest-valued function serves every query. It need not
be injective. Its output is added to a possibly nonzero register,
and arbitrary workspace can be entangled with both query registers.
-/
namespace FormalProof4FHE.HasteBoots.HayateTableQuery

open NativeRootMessage (Digest)
open HayateWave (Wave)
open HayateSide (Visible Memory Space)
open HayateSupport (piece call slice)
open HayatePurification (Hash embed factor wrap)
open HayateChallenge (permute)
open Matrix Quantum Finset
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable {X B : Type} [Fintype X] [DecidableEq X]

abbrev Query (X : Type) := X × Digest
abbrev Joint (X : Type) := Query X × Hash X

def unpack (v : Hash X → Wave (Visible X B)) (b : B) : Wave (Joint X) :=
  fun z => factor X * v z.2 (z.1,b)

def matrix (X : Type) [Fintype X] [DecidableEq X] :=
  (1 : Matrix (Query X) (Query X) ℂ) ⊗ₖ embed X

theorem block (v : Hash X → Wave (Visible X B)) (b : B) :
    piece (wrap v) b = matrix X *ᵥ unpack v b := by
  funext z
  change (embed X *ᵥ (fun h => factor X * v h (z.1,b))) z.2 = _
  rw [matrix,mulVec,mulVec,dotProduct,dotProduct,Fintype.sum_prod_type]
  refine Eq.symm ?_
  rw [sum_eq_single z.1]
  · simp [kroneckerMap_apply,unpack]
  · intro a _ ne
    simp [kroneckerMap_apply,Ne.symm ne]
  simp

def answer (h : Hash X) : Equiv.Perm (Visible X B) :=
  Equiv.prodCongr (oracleEquiv h) (Equiv.refl B)

def ask (h : Hash X) (v : Wave (Visible X B)) : Wave (Visible X B) :=
  v ∘ (answer h).symm

theorem column (v : Hash X → Wave (Visible X B)) (b : B) :
    tableOracle (id : Hash X → X → Digest) *ᵥ unpack v b =
      unpack (fun h => ask h (v h)) b := by
  let e := tableOracleEquiv (id : Hash X → X → Digest)
  funext z
  rw [mulVec,dotProduct,sum_eq_single (e.symm z)]
  · rw [tableOracle_apply,ite_eq_left (e.apply_symm_apply z).symm,one_mul]
    rfl
  · intro a _ ne
    have no : z ≠ e a := by
      intro hz
      exact ne ((congrArg e.symm hz).trans (e.symm_apply_apply a)).symm
    rw [tableOracle_apply,ite_eq_right no,zero_mul]
  simp

theorem query [Fintype B] [DecidableEq B] (v : Hash X → Wave (Visible X B)) :
    call (compressedOracle X Digest) (wrap v) = wrap (fun h => ask h (v h)) := by
  have eq : compressedOracle X Digest * matrix X =
      matrix X * tableOracle (id : Hash X → X → Digest) :=
    compressedOracle_mul_one_kronecker_compressAll_mul_basisMatrix
  funext i
  let b := i.1.2
  change piece (call (compressedOracle X Digest) (wrap v)) b (i.1.1,i.2) =
    piece (wrap (fun h => ask h (v h))) b (i.1.1,i.2)
  rw [slice,block,mulVec_mulVec,eq,← mulVec_mulVec,column,block]

end
end FormalProof4FHE.HasteBoots.HayateTableQuery
