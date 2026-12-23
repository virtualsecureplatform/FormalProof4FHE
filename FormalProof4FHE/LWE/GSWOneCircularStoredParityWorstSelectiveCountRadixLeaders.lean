import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRelevant

/-! # Counting the top successful secrets in each record class -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

section Rank

variable {X Y : Type} [Fintype X] [Fintype Y]
  (code : X → Y) (ok : X → Prop) (p : X → ℝ) (m : ℕ)

noncomputable def ahead (x : X) :=
  Finset.univ.filter fun t ↦ ok t ∧ code t = code x ∧ p x ≤ p t

noncomputable def leaders :=
  Finset.univ.filter fun x ↦ ok x ∧ (ahead code ok p x).card < m

theorem leaders_bound : (leaders code ok p m).card ≤ Fintype.card Y * m := by
  let A := fun y ↦ (leaders code ok p m).filter fun t ↦ code t = y
  have he (y : Y) : (A y).card ≤ m := by
    by_cases h : (A y).Nonempty
    · obtain ⟨x,hx,hm⟩ := Finset.exists_min_image (A y) p h
      obtain ⟨hx',hc⟩ := Finset.mem_filter.mp hx
      have hs : A y ⊆ ahead code ok p x := by
        intro t ht
        obtain ⟨ht',htc⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht').2.1,
          htc.trans hc.symm,hm t ht⟩
      exact (Finset.card_le_card hs).trans (Finset.mem_filter.mp hx').2.2.le
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs : leaders code ok p m ⊆ Finset.univ.biUnion A := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨code x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ he y)

end Rank


theorem leaders_rare {Y : Type} [Fintype Y] (code : Secret k → Y)
    (ok : Secret k → Prop) (p : Secret k → ℝ) (m : ℕ)
    (h : Fintype.card Y * m * 2^k ≤ 2^N) :
    (expectation secrets fun t ↦ if t ∈ leaders code ok p m then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k := by
  have hc := (Nat.mul_le_mul_right _ (leaders_bound code ok p m)).trans h
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    mul_one,Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  conv at hc => rhs; rw [show N = binaryDimension k by exact Nat.mul_one _]
  exact_mod_cast hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
