import FormalProof4FHE.LWE.GSWOneCircularHiddenRowBlank

/-! # An unconditional weak criterion on tables with one fixed secret coordinate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open TriangleWeak (Weak bits)
open SampleMix (fixed)

/-! ## Two laws of the table for one fixed short secret coordinate -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tr" => IntervalTriangle.Table k
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "sig" => IntervalTriangle.signals k

abbrev Tape := Ks × (Ys)

/-- The mask is always fresh. The two branches may put different
distributions on the remaining secret bits and on bounded errors. -/
def view (i : ℕ) (c : Bool) (μ : ProbComp (Tape k)) : ProbComp Tr := do
  let x ← μ
  trial k (fun j ↦ if j.val = i then c else x.1 j) x.2

def Valid (μ : ProbComp (Tape k)) :=
  ∀ x ∈ support μ, ∀ j, (LatticeCrypto.centeredRepr (x.2 j)).natAbs ≤ B

def freshTape : ProbComp (Tape k) := do
  let s ← $ᵗ Ks
  let e ← ProbComp.sampleIID n (narrow J)
  pure (s,e)

theorem valid : Valid k (freshTape k) := by
  intro x hx j
  simp only [freshTape,mem_support_bind_iff,mem_support_pure_iff] at hx
  obtain ⟨s,_,e,he,rfl⟩ := hx
  exact narrow_support_bound J _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)

def reader (i r : ℕ) (F : offer) : test :=
  if h : i < d then erase ⟨i,h⟩ (CoupledVote.reader k r F) else CoupledVote.reader k r F

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) :=
  FirstMask.budget (CoupledVote.budget r P)

theorem efficient (i r : ℕ) (P : Polynomial ℕ) (F : offer) (h : Mixture (wires k) F (P.eval k)) :
    Mixture sig (reader k i r F) ((budget r P).eval k) := by
  have hf := CoupledVote.efficient k r P F h
  have hh := FirstMask.bound k (CoupledVote.budget r P)
  unfold FirstMask.gates at hh
  unfold reader budget
  split
  · exact TableMoment.grow (cheap _ hf) (by omega)
  · exact TableMoment.grow hf (by omega)

theorem off (i r : ℕ) (hi : i < d) (hv : B ≤ v) (F : offer)
    (μ : ProbComp (Tape k)) (hm : Valid k μ) :
    |score (view k i false μ) (reader k i r F) -
      score (IntervalTriangle.source k) (CoupledVote.reader k r F)| ≤ TriangleWeak.drift k r := by
  unfold view
  rw [reader,dite_eq_left hi]
  rw [← expectation_const μ (score (IntervalTriangle.source k) (CoupledVote.reader k r F))]
  unfold score
  rw [bind_assoc,PartialSearch.event]
  refine NativeBias.iid_average _ _ _ fun x hx ↦ ?_
  let s : Ks := fun j ↦ if j.val = i then false else x.1 j
  change |score (trial k s x.2) _ - _| ≤ _
  rw [trial,preserves _ _ _ (by simp [s])]
  exact resample k hv r F s x.2 (hm x hx)

theorem onCase (i r : ℕ) (hi : i < d) (F : offer) (μ : ProbComp (Tape k)) :
    score (view k i true μ) (reader k i r F) = score ($ᵗ Tr) (CoupledVote.reader k r F) := by
  unfold view
  rw [reader,dite_eq_left hi]
  unfold score
  rw [bind_assoc,PartialSearch.event]
  refine (congrArg (expectation μ) (funext fun x ↦ ?_)).trans (expectation_const _ _)
  exact uniform _ _ _ (by simp) _

noncomputable def gap (i : ℕ) (μ ν : ProbComp (Tape k)) (D : test) :=
  |score (view k i false μ) D - score (view k i true ν) D|

theorem compare (i r : ℕ) (hi : i < d) (hv : B ≤ v) (F : offer)
    (μ ν : ProbComp (Tape k)) (hm : Valid k μ) :
    |gap k i μ ν (reader k i r F) - CoupledVote.outcome k r F| ≤ TriangleWeak.drift k r := by
  rw [gap,onCase k i r hi]
  unfold CoupledVote.outcome IntervalTriangle.difference
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact off k i r hi hv F μ hm

end

/-! ## Weak indistinguishability at a single coordinate without a baseline premise -/

section

abbrev Tapes := ∀ i, ProbComp (Tape i)
def Inside (p : ℕ → ℕ) := ∀ᶠ i in atTop, p i < aux i

theorem first : Inside (fun _ ↦ 0) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi
  change 0 < FreeSet.rounds i at hi
  change 0 < 2 * FreeSet.rounds i * (FreeSet.index i + 1)^2
  positivity

def Compiled (p : ℕ → ℕ) (μ ν : Tapes) (F : Observers) :=
  ∀ r : ℕ, Weak (fun i ↦ gap i (p i) (μ i) (ν i) (reader i (p i) r (F i)))

/-- A statement only about the two short conditional distributions. -/
def Private (p : ℕ → ℕ) (μ ν : Tapes) :=
  ∀ (P : Polynomial ℕ) (D : Readers), Efficient P D →
    Weak (fun i ↦ gap i (p i) (μ i) (ν i) (D i))

theorem compiled {p : ℕ → ℕ} (hp : Inside p) (μ ν : Tapes)
    (hm : ∀ᶠ i in atTop, Valid i (μ i)) (F : Observers) :
    DigitSlice.Secure noise F ↔ Compiled p μ ν F := by
  rw [CoupledVote.compiled]
  apply forall_congr'
  intro r
  symm
  refine SampleTest.weak_iff (TriangleWeak.drift_small r) ?_
  filter_upwards [hp,hm,IntervalTriangle.enough] with i hi hu hv
  exact compare i _ r hi hv (F i) _ _ hu

theorem full_iff {p : ℕ → ℕ} (hp : Inside p) (μ ν : Tapes)
    (hm : ∀ᶠ i in atTop, Valid i (μ i)) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled p μ ν F :=
  ⟨fun h P F hf ↦ (compiled hp μ ν hm F).mp (h P F hf),
    fun h P F hf ↦ (compiled hp μ ν hm F).mpr (h P F hf)⟩

theorem sufficient {p : ℕ → ℕ} (hp : Inside p) (μ ν : Tapes)
    (hm : ∀ᶠ i in atTop, Valid i (μ i)) (h : Private p μ ν) : Full := by
  refine (full_iff hp μ ν hm).mpr fun P F hf r ↦ ?_
  exact h (budget r P) (fun i ↦ reader i (p i) r (F i))
    (fun i ↦ efficient i (p i) r P _ (hf i))

theorem fresh_iff : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      Compiled (fun _ ↦ 0) freshTape freshTape F :=
  full_iff first _ _ (Eventually.of_forall valid)

theorem family (h : Private (fun _ ↦ 0) freshTape freshTape) :
    Operational.Reusable noise ∧ Full :=
  ⟨Operational.interval_correct,sufficient first _ _ (Eventually.of_forall valid) h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenRow
