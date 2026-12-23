import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixScale

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

def lowInputs := state w (fun t : Coords k × Fin d₀ ↦ fun C : LowColumns k ↦ C t.1 t.2)

theorem reduce_bit (x : R) (a : Fin w) :
    (word w (reduceWord k x)).getLsbD a.val = (word (width k) x).getLsbD a.val := by
  have ha : a.val < width k := lt_of_lt_of_le a.isLt (Nat.sub_le _ _)
  have he : reduceWord k x = (↑x.val : S) :=
    (congrArg (reduceWord k) (ZMod.natCast_zmod_val x)).symm.trans (map_natCast _ _)
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,decide_eq_true ha,Bool.true_and]
  rw [he,ZMod.val_natCast,show D = 2^w by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true a.isLt,Bool.true_and]

theorem reduce_wires :
    Builds (matrixWires k) (pull (reduceMatrix k) (lowInputs k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨ij,a⟩,rfl⟩,rfl⟩
  refine ⟨(ij,⟨a.val,lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩),?_⟩
  funext C
  exact (reduce_bit k (C ij.1 ij.2) a).symm

theorem up_gates {X : Type} (F : X → S) :
    Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w F)
      (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires (width k) (upWord k ∘ F)) 0 := by
  have h (a : Fin (width k)) :
      Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w F)
        {fun x ↦ (word (width k) (upWord k (F x))).getLsbD a.val} 0 := by
    by_cases ha : L ≤ a.val
    · refine single ⟨⟨a.val-L,by have := a.isLt; omega⟩,?_⟩
      funext x
      exact (up_bit k (F x) a ha).symm
    simp only [word,BitVec.getLsbD_ofNat,up_val,show W = 2^L from rfl,
      Nat.testBit_two_pow_mul,decide_eq_false ha,Bool.false_and,Bool.and_false]
    exact .constant _ _
  simpa only [mul_zero] using! bank _ h

abbrev LowSolver (j : ℕ) := LowColumns j → LowSolution j

variable (T : LowSolver k)
def liftSolver (C : Columns k) : Solution k := upWord k ∘ T (reduceMatrix k C)

def LowFits (b : ℕ) := ∀ i, Has (lowInputs k) w (fun C ↦ T C i) b

theorem lift_gates {b : ℕ} (ht : LowFits k T b) (i : Coords k) :
    Has (matrixWires k) (width k) (fun C ↦ liftSolver k T C i) b := by
  have h := (reduce_wires k).series ((ht i).subst (reduceMatrix k))
  have he : pull (reduceMatrix k)
      (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w (fun C ↦ T C i)) =
      Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w
        (fun C ↦ T (reduceMatrix k C) i) := by
    unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
    rw [← Set.range_comp]
    rfl
  rw [he] at h
  exact (h.series (up_gates k _)).budget (by omega)

noncomputable def lowCheck (C : LowColumns k) : ProbComp Bool := pure (decide (LowSolves k C (T C)))

theorem low_success :
    Pr[= true | ($ᵗ LowColumns k) >>= lowCheck k T].toReal =
      successOn k (fun C ↦ pure (liftSolver k T C)) ($ᵗ Columns k) := by
  rw [← probOutput_congr (rfl : true = true) (push (reduceMatrix k) (reduce_onto k) (lowCheck k T))]
  unfold successOn checkSolution
  simp only [map_pure,liftSolver,solves_up,lowCheck]

theorem low_sis_secure (hs : UniformSIS) (P : Polynomial ℕ) (F : ∀ j, LowSolver j)
    (hf : ∀ j, LowFits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      Pr[= true | ($ᵗ LowColumns j) >>= lowCheck j (F j)].toReal) := by
  simp_rw [low_success]
  exact hs _ ⟨P,fun j ↦ liftSolver j (F j),fun _ ↦ rfl,fun j ↦ lift_gates j _ (hf j)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
