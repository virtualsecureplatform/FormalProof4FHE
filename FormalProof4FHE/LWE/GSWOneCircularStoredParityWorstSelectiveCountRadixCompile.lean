import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRepair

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

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

variable (F : Columns k → Batch k)

theorem mod_view_wires :
    Builds (Circuit.wires k) (pull (modView k) (batch D N M w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,a⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨(i,j,⟨a.val,lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩),rfl⟩,?_⟩
  funext v
  cases i <;> exact (reduce_bit k _ a).symm

theorem mod_view_fits {b : ℕ} (hg : SmallFits k g b) : Fits k (g ∘ modView k) b := by
  intro i
  have h := (hg i).subst (modView k)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((mod_view_wires k).series h).budget (by omega)

theorem scale_gates {X : Type} (V : X → R) :
    Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires (width k) V)
      (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires (width k)
        (upWord k ∘ reduceWord k ∘ V)) 0 := by
  refine Builds.series (m := 0) (n := 0) (.wires ?_) (up_gates k (reduceWord k ∘ V))
  rintro _ ⟨a,rfl⟩
  refine ⟨⟨a.val,lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩,?_⟩
  funext x
  exact (reduce_bit k _ a).symm

theorem repaired_gates (A B : Polynomial ℕ)
    (hF : BatchSize (matrixWires k) (width k) F (A.eval k))
    (hg : SmallFits k g (B.eval k)) (i : Coords k) :
    Has (matrixWires k) (width k) (fun C ↦ repairedSolver k g F C i) ((Worst.solverPoly A B).eval k) := by
  let V := fun C ↦ answerOn k F (g ∘ modView k) C i
  have he : (fun C ↦ repairedSolver k g F C i) = upWord k ∘ reduceWord k ∘ V := by
    funext C
    let v := Worst.finish k C (F C)
    exact congrArg (upWord k) (congrFun (mod_candidate k (g (modView k v)) v).symm i)
  rw [he]
  exact ((answer_gates k A B F _ hF (mod_view_fits k g hg) i).series
    (scale_gates k V)).budget (by omega)

noncomputable def draftScore :=
  expectation ($ᵗ Columns k) fun C ↦
    if lowAccepts k (g (draftLow k F C)) (draftLow k F C) then (1:ℝ) else 0

theorem draft_bound (hk : 3 ≤ k) :
    draftScore k g F ≤ successOn k (fun C ↦ pure (repairedSolver k g F C)) ($ᵗ Columns k) +
      (1/2:ℝ)^k := by
  refine le_trans ?_ (add_le_add le_rfl (badSeed_small k hk))
  unfold draftScore successOn
  rw [PartialSearch.event,← expectation_add]
  apply Span.mono_E
  intro C
  simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]
  by_cases h : badSeed k C
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  rw [ite_eq_right h,repair_solves k g F C h,add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
