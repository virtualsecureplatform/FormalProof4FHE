import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitTernary

/-! # Ordinary uniform ternary SIS hardness at the packed dimensions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

def matrixSignals : Signals Mat :=
  Set.range (fun z : Fin D × Fin N × Fin W ↦ fun A : Mat ↦
    (word W (A z.1 z.2.1)).getLsbD z.2.2.val)

def kernelFits (T : Mat → Vec) (a : ℕ) :=
  ∀ i, Has (matrixSignals k) W (fun A ↦ T A i) a

theorem output_wires (T : Mat → Vec) {a : ℕ} (h : kernelFits k T a) (i : Fin N) :
    Has inputsN W (fun x ↦ T x.1 i) a := by
  have hw : Builds inputsN (pull Prod.fst (matrixSignals k)) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨j,r,l⟩,rfl⟩,rfl⟩
    exact ⟨(some j,r,l),rfl⟩
  have ht := (h i).subst (Prod.fst : In → Mat)
  unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
  rw [← Set.range_comp] at ht
  simpa only [zero_add] using! hw.series ht

set_option maxHeartbeats 800000 in
theorem check_gates (T : Mat → Vec) {a : ℕ} (h : kernelFits k T a) :
    Builds inputsN {dualCheck k T} (dualCost N D W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have ho := output_wires k T h
  have hz := allZero hq (fun x : In ↦ T x.1) ho
  have hs := every (fun i (x : In) ↦ (centeredRepr (T x.1 i)).natAbs ≤ 1)
    (fun i ↦ interval hq (ho i) 1)
  have hm (j : Fin D) (i : Fin N) : Has inputsN W (fun x ↦ x.1 j i) 0 := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask j i
  have hk := allZero hq (fun x : In ↦ x.1 *ᵥ T x.1) (fun j ↦ dot hq (hm j) ho)
  rw [Fintype.card_fin] at hk hs hz
  have hb (i : Fin N) : Has inputsN W (fun x ↦ x.2 i) 0 := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body i
  have hn := interval hq (dot hq hb ho) (boundN)
  have ht := combine (combine hz (combine hs hk (· && ·))
      (fun z r ↦ !z && r)) hn (· && ·)
  convert ht using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [dualCheck,ternary,mag,dotProduct]
  rfl

theorem n_le : N ≤ count k + count k := by
  have h := samples_fit k
  simp only [Rows.Projection.Dual.countCols,Rows.Coords,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin] at h
  omega

theorem kernel_cost (B : Polynomial ℕ) : dualCost N D W (B.eval k) ≤ (dualPoly B).eval k := by
  refine le_trans ?_ (dual_poly k B)
  have hn : N ≤ Rows.Projection.Dual.countCols k := by
    simp only [Rows.Projection.Dual.countCols,Rows.Coords,Fintype.card_sum,
      Fintype.card_unit,Fintype.card_fin]
    omega
  have hd : D ≤ Rows.Projection.depth k := Nat.le_self_pow (by decide : 2 ≠ 0) _
  unfold dualCost window dotCost
  dsimp only
  gcongr

theorem room : ∀ᶠ j in Filter.atTop, 8 * (dimension j * narrowPrecision j) < modulus j := by
  filter_upwards [Rows.Projection.Dual.room] with j hj
  refine lt_of_le_of_lt ?_ hj
  unfold Rows.Projection.Dual.limit
  have hn : dimension j ≤ Rows.Projection.Dual.countCols j := by
    simp only [Rows.Projection.Dual.countCols,Rows.Coords,Fintype.card_sum,
      Fintype.card_unit,Fintype.card_fin]
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (Nat.le_mul_of_pos_right _
    (by unfold wideRadius GSWOneCircular.weight radius; positivity)))

abbrev KernelSolver (j : ℕ) :=
  Matrix (Fin (scale j)) (Fin (dimension j)) (ZMod (modulus j)) →
    Fin (dimension j) → ZMod (modulus j)

theorem compile_test (T : KernelSolver k) (B : Polynomial ℕ) (h : kernelFits k T (B.eval k)) :
    ∃ g : Input scale k → Bool, Builds (inputs scale k) {g} ((dualPoly B).eval k) ∧
      LearningWithErrors.realAdvantage challenge (trial k T) = Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost scale k g :=
  extendSamples χ (n_le k) (dualCheck k T) ((check_gates k T h).budget (kernel_cost k B))

theorem uniform_hard (hl : Hard scale) (B : Polynomial ℕ) (T : ∀ j, KernelSolver j)
    (h : ∀ j, kernelFits j (T j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (kernelRate j (T j))) := by
  choose g hg he using fun j ↦ compile_test j (T j) B (h j)
  have ht := hl (dualPoly B) g hg
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht ht)
  filter_upwards [room] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul,← he j]
  exact test_bound j _ hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
