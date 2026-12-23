import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothReserve

/-! # The exact subset sum of padded binary LWE samples -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

abbrev Observer (i r : ℕ) :=
  BatchTranscript (ZMod (modulus i)) (size i - 1) (r+1) →
    ((Fin (size i - 1) → ZMod (modulus i)) × ZMod (modulus i)) → Bool

def padded (a : Coins) (x : X) : X :=
  (x.1,x.2 + Fin.cons 0 (fun i ↦ pad (a i)))

def coeff (b : Bool) (s : S) : Fin (n+1) → R :=
  binaryEmbed (Fin.cons b s)

def syndrome (x : X) (b : Bool) (s : S) : Out :=
  (x.1 *ᵥ coeff k n b s,x.2 ⬝ᵥ coeff k n b s)

def rows (y : Y) (A : Raw) : AType :=
  Matrix.of fun i ↦ Fin.cons (y i) (fun j ↦ A j i)

def errSum (e : V) (s : S) : R :=
  ∑ i, if s i then e i.succ else 0

def shear (z : Y) (x : Out) : Out := (x.1,z ⬝ᵥ x.1 + x.2)

theorem mask_formula (y : Y) (A : Raw) (b : Bool) (s : S) :
    rows k n y A *ᵥ coeff k n b s = tail A s + if b then y else 0 := by
  funext i
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,rows,Matrix.of_apply,
    coeff,binaryEmbed,Fin.cons_zero,Fin.cons_succ,tail,Pi.add_apply,Finset.sum_apply]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    cases s l <;> simp
  cases b <;> simp

theorem noise_formula (a : Coins) (e : V) (b : Bool) (s : S) :
    (e ⬝ᵥ coeff k n b s) + (Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0
      (fun i ↦ pad (a i)) ⬝ᵥ coeff k n b s) =
        head (errSum k n e) a s + if b then e 0 else 0 := by
  simp only [dotProduct,Fin.sum_univ_succ,coeff,binaryEmbed,Fin.cons_zero,Fin.cons_succ,
    head,errSum,ite_self,zero_add,mul_ite,mul_one,mul_zero]
  abel

theorem syndrome_real (a : Coins) (y z : Y) (A : Raw) (e : V) (b : Bool) (s : S) :
    syndrome k n (padded k n a (rows k n y A,z ᵥ* rows k n y A + e)) b s =
      shear k z (sample (errSum k n e) (A,a) s + if b then (y,e 0) else 0) := by
  simp only [syndrome,padded,add_dotProduct,← dotProduct_mulVec,mask_formula]
  rw [add_assoc,noise_formula]
  cases b <;> simp [shear,sample]

theorem err_short (hn : n ≤ N) (e : V)
    (he : ∀ i, (centeredRepr (e i)).natAbs ≤ narrowPrecision k) (s : S) :
    ∃ l : ℤ, (l:R) = errSum k n e s ∧ l.natAbs ≤ B := by
  refine ⟨centeredRepr _,(centeredRepr_intCast _).symm,?_⟩
  unfold errSum
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ narrowPrecision k) ?_).trans ?_
  · intro i _
    split
    · exact he _
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (narrowPrecision k))
  simpa using Nat.mul_le_mul_right (narrowPrecision k) hn

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
