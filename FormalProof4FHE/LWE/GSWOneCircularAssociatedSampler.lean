import FormalProof4FHE.LWE.GSWOneCircularSplitSeedGates

/-! # Independent triangular tables with exact narrow errors -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Associated
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths)
open SplitSeed (judge signals)
open BoundedUniform (ticketWidth drawBits sampleFin evalDist_drawBits)

/-! ## The narrow sampler as a deterministic map on a uniform tape -/

section

variable (n : ℕ) [NeZero n]
local notation "D" => Fin (2 ^ ticketWidth n)

def pick : (t : ℕ) → (Fin t → D) → Fin n
  | 0, _ => ⟨0,NeZero.pos _⟩
  | t+1, c =>
    if h : (c 0).val < n then ⟨(c 0).val,h⟩ else pick t (Fin.tail c)

theorem ticket (t : ℕ) :
    evalDist (pick n t <$> ProbComp.sampleIID t ($ᵗ D)) =
      evalDist (sampleFin n t) := by
  induction t with
  | zero =>
    simp [ProbComp.sampleIID,Fin.mOfFn,sampleFin,pick]
  | succ t ih =>
    simp only [ProbComp.sampleIID,Fin.mOfFn,sampleFin,
      map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    rw [evalDist_bind (drawBits _),evalDist_drawBits,← evalDist_bind]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    simp only [pick,Fin.cons_zero,Fin.tail_cons]
    by_cases hb : b.val < n
    · simp only [dite_eq_left hb]
      exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
        (ProbComp.sampleIID t ($ᵗ D)) (by simp) (pure (⟨b.val,hb⟩ : Fin n))
    simp only [dite_eq_right hb]
    simpa only [map_eq_bind_pure_comp,Function.comp_def,ProbComp.sampleIID] using ih

theorem uniform (t : ℕ) :
    evalDist (pick n t <$> ($ᵗ (Fin t → D))) = evalDist (sampleFin n t) := by
  rw [← ticket]
  exact (evalDist_map_eq_of_evalDist_eq (FiniteProduct.evalDist_sampleIID_uniform _) _).symm

end

/-! ## Independent bounded errors with the exact narrow law -/

section

variable (i : ℕ)
local notation "precision" => narrowPrecision i
local notation "spec" => GaussianIntegerWeights.modularTable (modulus i)
  (narrowWidth i) (narrowPrecision i)
local notation "Q" => ZMod (modulus i)

abbrev Tape := Fin precision → Fin (2 ^ ticketWidth (spec).ticketCount)

def draw (x : Tape i) : Q :=
  WeightedSampler.selectList (spec).entries (spec).fallback
    (pick (spec).ticketCount precision x).val

theorem scalar : evalDist (draw i <$> ($ᵗ Tape i)) = evalDist (narrow i) := by
  have h := evalDist_map_eq_of_evalDist_eq (uniform (spec).ticketCount precision)
    (fun t ↦ WeightedSampler.selectList (spec).entries (spec).fallback t.val)
  rw [Functor.map_map] at h
  exact h

theorem bounded (x : Tape i) :
    (LatticeCrypto.centeredRepr (draw i x)).natAbs ≤ precision := by
  apply narrow_support_bound i
  rw [mem_support_iff,← probOutput_congr rfl (scalar i),← mem_support_iff,
    support_map,support_uniformSample]
  exact ⟨x,Set.mem_univ _,rfl⟩

def fill (r : ℕ) (x : Fin r → Tape i) := fun c ↦ draw i (x c)

theorem iid (r : ℕ) :
    evalDist (fill i r <$> ($ᵗ (Fin r → Tape i))) =
      evalDist (ProbComp.sampleIID r (narrow i)) := by
  have h := evalDist_map_eq_of_evalDist_eq
    (FiniteProduct.evalDist_sampleIID_uniform (alpha := Tape i) r) (fill i r)
  rw [← h]
  unfold fill ProbComp.sampleIID
  rw [FiniteProduct.map_fin_mOfFn_const]
  exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ (fun _ ↦ scalar i)

end

/-! ## A pair of independent input tables given their two secrets -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "view" => BareTriangle.view m k

local notation "pairs" => Nat.choose (m.len k) 2
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)

local notation "pair" => NativeTriangle.Table m k × NativeTriangle.Table m k
local notation "testFn" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool

abbrev Coins := (Fin pairs → Tape idx) × Mask

def build (s : Keys) (flag : Bool) (r : Coins m k) : Tr :=
  table m k r.2 s (fill idx pairs r.1) flag

theorem law (s : Keys) (flag : Bool) :
    evalDist (build m k s flag <$> ($ᵗ Coins m k)) =
      evalDist (view s flag) := by
  rw [← evalDist_map_eq_of_evalDist_eq FiniteProduct.evalDist_independent_uniform_product]
  unfold BareTriangle.view BareTriangle.sample
  rw [evalDist_bind (ProbComp.sampleIID _ _),← iid,← evalDist_bind]
  simp only [build,TableSeed.table,TableSeed.entry,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]

def sample (s t : Keys) : ProbComp (pair) := do
  let Y ← view s false
  let Z ← view t true
  pure (Y,Z)

theorem two (s t : Keys) :
    evalDist (sample m k s t) = evalDist (do
      let lowTape ← $ᵗ Coins m k
      let u₀ ← $ᵗ Coins m k
      pure (build m k s false lowTape,build m k t true u₀)) := by
  unfold sample
  rw [evalDist_bind (view s false),← law m k s false,← evalDist_bind]
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  rw [evalDist_bind (view t true),← law m k t true,← evalDist_bind]
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]

theorem expected (s t : Keys) (F : testFn) :
    score (sample m k s t) F = 𝔼 r : Coins m k, 𝔼 w : Coins m k,
      Pr[= true | F (build m k s false r,build m k t true w)].toReal := by
  unfold score
  rw [← probOutput_congr rfl
    (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (two m k s t).symm F)]
  simp only [bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

end

end FormalProof4FHE.LWE.GSWOneCircular.Associated
