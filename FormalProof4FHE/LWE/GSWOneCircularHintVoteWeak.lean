import FormalProof4FHE.LWE.GSWOneCircularHintVoteBalance

/-! # Weak security for the combined test of one hint change -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintVote
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ColumnSum (reader)
open TriangleWeak (Weak)

open SignedError (symmetric)

open HintHole (test swap)
open RepeatedTests (both)

/-! ## A single reader for the two endpoint corrections -/

section

/-! ## Trying both possible endpoint corrections -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

noncomputable def branch (c : Col) (r : ℕ) (F : offer) (a : Bool) : Test :=
  orient (polarity k r F) (test k c a (TriangleWeak.reader k r F))

noncomputable def votes (c : Col) (r : ℕ) (F : offer) : Test :=
  either (branch k c r F)

noncomputable def good (c : Col) (r : ℕ) (F : offer) :=
  score quad (votes k c r F)

noncomputable def bad (c : Col) (r : ℕ) (F : offer) :=
  score quad (votes k c r F ∘ swap k c)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) :=
  let Q := FirstMask.budget (TriangleWeak.budget r P)
  Q+1+1+(Q+1+1)+1+1

theorem efficient (c : Col) (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (votes k c r F) ((budget r P).eval k) := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_one]
  exact build (fun a ↦ direction (polarity k r F)
    (HintHole.efficient k _ (TriangleWeak.efficient k r P _ hf) c a))

theorem correct {r : ℕ} {F : offer} {δ : ℝ} (hc : HintHole.Close k r F δ) (c : Col) :
    target k r F - δ ≤ good k c r F := by
  rw [good,FirstParity.marginal]
  refine Finset.le_expect Finset.univ_nonempty fun s _ ↦ ?_
  obtain ⟨a,ha⟩ := (hc c).1 s
  refine le_trans ?_ (lower _ (branch k c r F) a)
  rw [branch,decision]
  rw [← deviation (polarity k r F)] at ha
  exact sub_le_iff_le_add.mpr (by unfold target; linarith [(abs_le.mp ha).1])

theorem flipped {r : ℕ} {F : offer} {δ : ℝ} (hc : HintHole.Close k r F δ)
    (c : Col) (a : Bool) :
    |score quad (branch k c r F a ∘ swap k c) - reference k r F| ≤ δ := by
  have hm (D : Test) (x : Bool) : orient x D ∘ swap k c = orient x (D ∘ swap k c) := by
    cases x <;> rfl
  rw [branch,hm,decision,reference,deviation]
  exact (hc c).2 a

theorem incorrect {r : ℕ} {F : offer} {δ : ℝ} (hc : HintHole.Close k r F δ) (c : Col) :
    reference k r F - δ ≤ bad k c r F ∧ bad k c r F ≤ 2*(reference k r F + δ) := by
  let D : Bool → Test := fun a ↦ branch k c r F a ∘ swap k c
  have h (a : Bool) : |score quad (D a) - reference k r F| ≤ δ := flipped k hc c a
  change reference k r F - δ ≤ score quad (either D) ∧
    score quad (either D) ≤ 2*(reference k r F + δ)
  exact ⟨le_trans (by linarith [(abs_le.mp (h false)).1]) (lower quad D false),
    (upper quad D).trans (by linarith [(abs_le.mp (h false)).2,(abs_le.mp (h true)).2])⟩

noncomputable def rate (c : Col) (r : ℕ) (F : offer) :=
  (good k c r F + 1 - bad k c r F)/2

theorem finite (hv : B ≤ v) {r : ℕ} {F : offer} {δ : ℝ}
    (hc : HintHole.Close k r F δ) (c : Col) :
    1 - rate k c r F ≤ 1 - TriangleWeak.outcome k r F + (δ+δ) ∧
    1 - TriangleWeak.outcome k r F ≤
      4*(1-rate k c r F) + TriangleWeak.drift k r + (δ+δ) := by
  have hm := correct k hc c
  have hh := incorrect k hc c
  have hz := (abs_le.mp (balance k hv r F)).1
  have h₁ : target k r F ≤ 1 := by
    have h : SumVotes.left k r F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
    unfold target direct
    split <;> linarith [h.1,h.2]
  have h₂ : good k c r F ≤ 1 := (VoteCurve.unit _).2
  have hd := (abs_nonneg _).trans (flipped k hc c false)
  rw [← difference,rate]
  constructor <;> linarith [hh.1,hh.2]

end

end

/-! ## Transferring weak security through the combined vote -/

section

/-! ## A weak test at any eventually available position -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

theorem bound (r : ℕ) (F : offer) : TriangleWeak.outcome k r F ≤ 1 := by
  have h : SumVotes.left k r F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have u : SumVotes.right k r F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  change |SumVotes.left k r F - SumVotes.right k r F| ≤ 1
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,u.1,u.2]

end

theorem weak (hl : OuterLWE.Secure FreeSet.index aux) (r : ℕ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (p : ℕ → ℝ)
    (hp : ∀ᶠ i in atTop, ∃ c, p i = rate i c r (F i)) :
    Weak (fun i ↦ TriangleWeak.outcome i r (F i)) ↔ Weak p := by
  obtain ⟨δ,hd,hc⟩ := HintHole.uniform hl r P F hf
  constructor
  · intro h
    refine SumVotes.recover (a := 1) h
      (negligible_ofReal_add (TriangleWeak.drift_small r) (negligible_ofReal_add hd hd)) ?_
    filter_upwards [hc,hp,IntervalTriangle.enough,eventually_ge_atTop 4] with i hi ho hv hk
    obtain ⟨c,hc⟩ := ho
    rw [hc,pow_one]
    have he := (finite i hv hi c).2
    have h₀ := (abs_nonneg _).trans (balance i hv r (F i))
    have h₁ := (abs_nonneg _).trans (flipped i hi c false)
    have h₂ : 1 - TriangleWeak.outcome i r (F i) ≤
        4 * (1-rate i c r (F i) + (TriangleWeak.drift i r + (δ i+δ i))) := by
      linarith
    have hn := bound i r (F i)
    exact h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith))
  intro h
  refine SampleTest.transport h (negligible_ofReal_add hd hd) ?_
  filter_upwards [hc,hp,IntervalTriangle.enough] with i hi ho hv
  obtain ⟨c,hc⟩ := ho
  rw [hc]
  linarith [(finite i hv hi c).1]

end

end FormalProof4FHE.LWE.GSWOneCircular.HintVote
