import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixFixed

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

def repairedPass (C : Columns k) := lowAccepts k (g (draftLow k F C)) (draftLow k F C)

noncomputable def passTest (C : Columns k) : ProbComp Bool :=
  pure (decide (repairedPass k g F C))

noncomputable def simulatedRate :=
  expectation (liftedChallenge k) fun C ↦ if repairedPass k g F C then (1:ℝ) else 0

theorem pass_eq (μ : ProbComp (Columns k)) :
    Pr[= true | μ >>= passTest k g F].toReal =
    expectation μ (fun C ↦ if repairedPass k g F C then (1:ℝ) else 0) := by
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext C
  simp only [passTest,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]

variable (A B : Polynomial ℕ) (G : ∀ j, RadixGuess j) (T : ∀ j, Columns j → Batch j)

theorem simulated_secure (hs : UniformSIS)
    (hg : ∀ j, SmallFits j (G j) (B.eval j))
    (ht : ∀ j, BatchSize (matrixWires j) (width j) (T j) (A.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (simulatedRate j (G j) (T j))) := by
  let J : SolverFamily := fun j C ↦ pure (repairedSolver j (G j) (T j) C)
  have hc : MatrixCircuit J :=
    ⟨Worst.solverPoly A B,fun j ↦ repairedSolver j (G j) (T j),fun _ ↦ rfl,
      fun j ↦ repaired_gates j _ _ A B (ht j) (hg j)⟩
  have hu := lifted_uniform (fun j ↦ passTest j (G j) (T j))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hu
    (negligible_ofReal_add (hs J hc) DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  unfold ProbComp.boolDistAdvantage
  rw [pass_eq,pass_eq]
  refine le_trans ?_ (add_le_add le_rfl (draft_bound j (G j) (T j) hj))
  exact sub_le_iff_le_add.mp (le_abs_self _)

noncomputable def discarded :=
  expectation ($ᵗ LowSeed k) fun H ↦ expectation ($ᵗ Secret k) fun a ↦
    expectation (smallKey k a) fun X ↦ expectation ($ᵗ Columns k) fun C ↦
      let Y := completeLow k (projectLow k H X) C
      if repairedPass k g (fun _ ↦ canonicalDraft k X) Y ∧ ¬ repairedPass k g F Y
        then (1:ℝ) else 0

theorem discard_bounds :
    discarded k g F ≤ liftedJoint k g ∧
      liftedJoint k g ≤ discarded k g F + simulatedRate k g F := by
  simp only [discarded,liftedJoint,full_solves,simulatedRate,liftedChallenge,lowProjected,
    Span.bind_E,expectation_pure,repairedPass,exact_draft]
  constructor
  · apply Span.mono_E
    intro H
    apply Span.mono_E
    intro a
    apply Span.mono_E
    intro X
    apply Span.mono_E
    intro C
    split_ifs <;> grind
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_add]
  apply Span.mono_E
  intro a
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  split_ifs <;> grind


def RadixRetention : Prop :=
  ∀ (P : Polynomial ℕ) (U : ∀ j, RadixGuess j), (∀ j, SmallFits j (U j) (P.eval j)) →
    ∃ (Q : Polynomial ℕ) (V : ∀ j, Columns j → Batch j),
      (∀ j, BatchSize (matrixWires j) (width j) (V j) (Q.eval j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (discarded j (U j) (V j)))

theorem uniform_failure_of_radix (hl : Hard dimension) (hr : RadixRetention)
    (hc : ¬Circular) : ¬UniformSIS := by
  intro hs
  obtain ⟨P,U,hu,hn⟩ := (failure_iff_lifted hl).mp hc
  obtain ⟨Q,V,hv,hd⟩ := hr P U hu
  exact hn (negligible_of_le
    (fun j ↦ ENNReal.ofReal_le_ofReal (discard_bounds j (U j) (V j)).2)
    (negligible_ofReal_add hd (simulated_secure Q P U V hs hu hv)))

theorem circular_of_radix (hl : Hard depth) (hr : RadixRetention) : Circular := by
  by_contra hc
  exact uniform_failure_of_radix
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)
    hr hc (uniformSIS_of_binary hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
