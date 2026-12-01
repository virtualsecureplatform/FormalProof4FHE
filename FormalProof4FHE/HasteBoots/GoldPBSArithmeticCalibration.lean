module
public import FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration
public import FormalProof4FHE.HasteBoots.TupleLookupPair
public import FormalProof4FHE.HasteBoots.RequestLookupPairMiddle
public import FormalProof4FHE.HasteBoots.NativeExtensionFields
public import FormalProof4FHE.HasteBoots.RepeatedLookupPCSAlgebra
@[expose] public section

/-! Arithmetic for the native degree-1024, dimension-728, four-lane Gold
configuration with blind radix 256 and switching radix 32. The budget keeps
both blind estimates in the current public-output theorem. This module proves
the numerical ledger; applying it to the constructed verifier remains separate. -/
namespace FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration
open NativeBrakedownCalibration (Role)
noncomputable section

def q : ℕ := NativeFields.goldilocksModulus

def opening (role : Role) (queries : ℕ) : NNReal :=
  NativeBrakedownCalibration.error .goldilocks role queries

def zeroScalar (arity : ℕ) : NNReal :=
  ((arity : NNReal)/q)^4 + (15/(q : NNReal))^4 +
    (arity : NNReal)*(21/(q : NNReal))^4

def nttScalar (rows : ℕ) : NNReal :=
  ((rows : NNReal)/q)^4 + 8*(7/(q : NNReal))^4

def linearScalar (arity : ℕ) : NNReal := (arity : NNReal)*(7/(q : NNReal))^4

def pairScalar (active size : ℕ) : NNReal :=
  (size : NNReal)*(2/(q^3 : ℕ)) + ((active+size-1 : ℕ) : NNReal)/((q^3-size-1 : ℕ) : NNReal)

/-- Degree three is the native full-table branch. -/
def identityScalar (arity : ℕ) : NNReal :=
  (arity : NNReal)/(q^3 : ℕ) + (arity : NNReal)*(3/(q^3 : ℕ))

def zero (arity factors : ℕ) (pcs : NNReal) : NNReal := zeroScalar arity + (factors : NNReal)*pcs
def ntt (rows : ℕ) (pcs : NNReal) : NNReal := nttScalar rows + (pcs+pcs)
def linear (arity factors : ℕ) (pcs : NNReal) : NNReal := linearScalar arity + (factors : NNReal)*pcs
def lookup (active size arity sources helpers : ℕ) (sourcePCS helperPCS : NNReal) : NNReal :=
  pairScalar active size + (identityScalar arity + ((sources : NNReal)*sourcePCS+(helpers : NNReal)*helperPCS))

def blind (sourceQueries helperQueries : ℕ) : NNReal :=
  let s := opening .source sourceQueries
  let h := opening .helper helperQueries
  zero 18 33 s + 17*ntt 11 s + linear 19 18 s +
    lookup (2^21) 512 21 17 8 s h + linear 19 18 s +
    lookup (2^21) 512 21 17 8 s h + linear 19 7 s +
    (ntt 11 s + ntt 11 s + zero 18 2 s)

def tail (sourceQueries helperQueries : ℕ) : NNReal :=
  let s := opening .finalSource sourceQueries
  let h := opening .finalHelper helperQueries
  linear 9 1 s + 14*ntt 1 s + zero 8 27 s + linear 9 28 s +
    lookup (2^11) 64 11 27 13 s h + zero 8 1 s

def finiteBudget (sourceQueries helperQueries finalQueries finalHelperQueries : ℕ) : NNReal :=
  blind sourceQueries helperQueries + (blind sourceQueries helperQueries + tail finalQueries finalHelperQueries)

def scalarPart : NNReal :=
  2*(zeroScalar 18 + 17*nttScalar 11 + linearScalar 19 +
    (pairScalar (2^21) 512 + identityScalar 21) + linearScalar 19 +
    (pairScalar (2^21) 512 + identityScalar 21) + linearScalar 19 +
    (nttScalar 11+nttScalar 11+zeroScalar 18)) +
  (linearScalar 9 + 14*nttScalar 1 + zeroScalar 8 + linearScalar 9 +
    (pairScalar (2^11) 64 + identityScalar 11) + zeroScalar 8)

/-- All native limb counts and logical table sizes are literal public data. -/
theorem dimensions :
    2^8*4 = 1024 ∧ 728 ≤ 2^10 ∧
    256^7 ≤ q-1 ∧ q-1 < 256^8 ∧ 32^12 ≤ q-1 ∧ q-1 < 32^13 ∧
    2*(2^19) = 2^20 ∧ 4*(2^19) = 2^21 := by
  norm_num [q,NativeFields.goldilocksModulus]

/-- A Gold-specific bound preserves the margin lost by a uniform two-field
estimate. Both column miss terms and the proximity term are retained. -/
theorem opening_le (role : Role) (queries : ℕ) (enough : 544 ≤ queries) :
    opening role queries ≤ 1/2^164 + 1/2^141 :=
  add_le_add (NativeBrakedownCalibration.proximity_gold role)
    (NativeBrakedownCalibration.columns_le .goldilocks role queries enough)

theorem opening_coe (role : Role) (queries : ℕ) :
    (opening role queries : ENNReal) =
      RectangularPCSParameters.error q (NativeBrakedownCalibration.testWidth .goldilocks role)
        (NativeBrakedownCalibration.height .goldilocks role) (NativeBrakedownCalibration.message .goldilocks role)
        queries (NativeBrakedownCalibration.radius .goldilocks role) :=
  RectangularPCSParameters.finiteError_coe _ _ _ _ _ _ (NativeBrakedownCalibration.prime_nonzero .goldilocks)

theorem pair_coe (active size : ℕ) (enough : size+1 < q^3) :
    (pairScalar active size : ENNReal) = TupleLookupPair.error (q^3) 3 active size := by
  have alphabet : ((q^3 : ℕ) : NNReal) ≠ 0 := by norm_num [q,NativeFields.goldilocksModulus]
  have denominator : ((q^3-size-1 : ℕ) : NNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  simp only [pairScalar,TupleLookupPair.error,ENNReal.coe_add,ENNReal.coe_mul,
    ENNReal.coe_div alphabet,ENNReal.coe_div denominator,ENNReal.coe_natCast,ENNReal.coe_ofNat]
  rfl

/-- The repeated request budget is a maximum; native one-pair requests do not
introduce an extra digit-count multiplier. -/
theorem fixed_pair_budget (requests active size : ℕ) (positive : 0 < requests) (enough : size+1 < q^3) :
    RequestLookupPairMiddle.errorBudget (q^3) (fun _ : Fin requests => 3) (fun _ => size)
      (fun _ => active) (fun _ => 1) = (pairScalar active size : ENNReal) := by
  rw [pair_coe active size enough]
  simp only [RequestLookupPairMiddle.errorBudget,pow_one]
  apply le_antisymm
  · exact Finset.sup_le (fun _ _ => le_rfl)
  · exact Finset.le_sup (s := Finset.univ) (f := fun _ : Fin requests => TupleLookupPair.error (q^3) 3 active size)
      (Finset.mem_univ (⟨0,positive⟩ : Fin requests))

theorem identity_coe (arity : ℕ) :
    (identityScalar arity : ENNReal) =
      RepeatedLookupPCSAlgebra.error NativeExtensionFields.Goldilocks3 .full arity := by
  have alphabet : ((NativeFields.goldilocksModulus^3 : ℕ) : NNReal) ≠ 0 := by norm_num [NativeFields.goldilocksModulus]
  simp only [identityScalar,RepeatedLookupPCSAlgebra.error,RepeatedLookupPCSAlgebra.degree,
    NativeExtensionFields.goldilocks_card,q]
  simp only [ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_div alphabet,ENNReal.coe_natCast,ENNReal.coe_ofNat]
  rfl

theorem coefficient_ledger (sourceQueries helperQueries finalQueries finalHelperQueries : ℕ) :
    finiteBudget sourceQueries helperQueries finalQueries finalHelperQueries =
      300*opening .source sourceQueries + 32*opening .helper helperQueries +
      112*opening .finalSource finalQueries + 13*opening .finalHelper finalHelperQueries + scalarPart := by
  simp only [finiteBudget,blind,tail,zero,ntt,linear,lookup,scalarPart]
  ring

theorem scalarPart_le : scalarPart ≤ 1/2^156 := by
  rw [← NNReal.coe_le_coe]
  norm_num [scalarPart,zeroScalar,nttScalar,linearScalar,pairScalar,identityScalar,q,NativeFields.goldilocksModulus]

theorem finiteBudget_le_132 (sourceQueries helperQueries finalQueries finalHelperQueries : ℕ)
    (sourceEnough : 544 ≤ sourceQueries) (helperEnough : 544 ≤ helperQueries)
    (finalEnough : 544 ≤ finalQueries) (finalHelperEnough : 544 ≤ finalHelperQueries) :
    finiteBudget sourceQueries helperQueries finalQueries finalHelperQueries ≤ 1/2^132 := by
  rw [coefficient_ledger]
  calc
    _ ≤ (300 : NNReal)*(1/2^164+1/2^141) + 32*(1/2^164+1/2^141) +
        112*(1/2^164+1/2^141) + 13*(1/2^164+1/2^141) + 1/2^156 := by
      gcongr
      · exact opening_le .source sourceQueries sourceEnough
      · exact opening_le .helper helperQueries helperEnough
      · exact opening_le .finalSource finalQueries finalEnough
      · exact opening_le .finalHelper finalHelperQueries finalHelperEnough
      · exact scalarPart_le
    _ ≤ (1/2^132 : NNReal) := by rw [← NNReal.coe_le_coe]; norm_num

def budget (sourceQueries helperQueries finalQueries finalHelperQueries : ℕ) : ENNReal :=
  finiteBudget sourceQueries helperQueries finalQueries finalHelperQueries

theorem budget_le_132 (sourceQueries helperQueries finalQueries finalHelperQueries : ℕ)
    (sourceEnough : 544 ≤ sourceQueries) (helperEnough : 544 ≤ helperQueries)
    (finalEnough : 544 ≤ finalQueries) (finalHelperEnough : 544 ≤ finalHelperQueries) :
    budget sourceQueries helperQueries finalQueries finalHelperQueries ≤ 1/(2 : ENNReal)^132 := by
  have cast := ENNReal.coe_le_coe.mpr
    (finiteBudget_le_132 sourceQueries helperQueries finalQueries finalHelperQueries
      sourceEnough helperEnough finalEnough finalHelperEnough)
  simpa only [budget,ENNReal.coe_div (by positivity : (2 : NNReal)^132 ≠ 0),
    ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using cast

end
end FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration
