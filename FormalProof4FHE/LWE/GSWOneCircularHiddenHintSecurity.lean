import FormalProof4FHE.LWE.GSWOneCircularHiddenHintDigit

/-! # The original stored game via one missing hint bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenHint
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
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleWeak (Weak)

open SignedError (symmetric)
open PairSyndrome (hint)

open HintHole (test swap)

open SingleHint (read Fits Tests Admissible)

/-! ## The prediction probability of the two-completion test -/

section

/-! ## The signed probability identity -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

theorem one_input (μ : ProbComp Tr) (c : Col) (F : Test) (h : Rows) :
    2 * score μ (check k c (ask k c F) h) =
      score μ (read k F h) + 1 - score μ (read k (F ∘ swap k c) h) := by
  have hh := congrArg (expectation μ) (funext (point k c F h))
  rw [expectation_const_mul,SquaredBias.expectation_sub,expectation_add,expectation_const] at hh
  simp only [score,PartialSearch.event]
  exact hh

theorem identity (c : Col) (F : Test) :
    success k c (ask k c F) = (score quad F + 1 - score quad (F ∘ swap k c))/2 := by
  rw [← SingleHint.exact_reader,← SingleHint.exact_reader k (F ∘ swap k c),
    eq_div_iff_mul_eq (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  let μ (s : Ks) (h : Rows) := (fun X ↦ X + SingleHint.hidden k h) <$>
    Tangent.Twin.fixed sym n s
  have he (D : Joint) : SingleHint.real k D =
      𝔼 s, 𝔼 h, score (μ s h) (D (hint k s h)) := by
    simp only [SingleHint.real,SingleHint.answer,μ,score,map_eq_bind_pure_comp,Function.comp_apply,
      bind_assoc,LawfulMonad.pure_bind]
  have hh (s : Ks) (h : Rows) := one_input k (μ s h) c F (hint k s h)
  simp only [success,he,Finset.mul_expect,hh,Finset.expect_sub_distrib,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem efficient (c : Col) (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k)) :
    Fits k (ask k c F) ((FirstMask.budget P+1).eval k) := by
  rw [Polynomial.eval_add,Polynomial.eval_one]
  intro h
  have ht := SingleHint.build k P hf
  exact IntervalCover.Circuit.Gates.Decode.signed (ht (fill k c h)) (ht h)

end

end

/-! ## Full stored security via fallibility on one erased binary linear hint -/

section

/-! ## Weak prediction on the unreduced affine input with just one hint erased -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

noncomputable def probability (j : ℕ) (D : Joint) :=
  if h : j < n then success k ⟨j,h⟩ D else 1/2

noncomputable def predict (j r : ℕ) (F : offer) : Joint :=
  if h : j < n then ask k ⟨j,h⟩ (HintVote.votes k ⟨j,h⟩ r F) else fun _ _ ↦ pure false

theorem rate (j r : ℕ) (F : offer) (h : j < n) :
    probability k j (predict k j r F) = HintVote.rate k ⟨j,h⟩ r F := by
  simp only [probability,predict,dite_eq_left h,identity,HintVote.rate,HintVote.good,HintVote.bad]

theorem built (j r : ℕ) (P : Polynomial ℕ) (F : offer) (hf : Mixture (wires k) F (P.eval k)) :
    Fits k (predict k j r F) ((FirstMask.budget (HintVote.budget r P)+1).eval k) := by
  unfold predict
  split
  · exact efficient k _ _ (HintVote.efficient k _ r P F hf)
  exact fun _ ↦ VoteCurve.constant _ _ _

end

section

def Available (j : ℕ → ℕ) := ∀ᶠ i in atTop, j i < (aux i).choose 2

def Fallible (j : ℕ → ℕ) (D : Tests) :=
  Weak (fun i ↦ probability i (j i) (D i))

def Private (j : ℕ → ℕ) :=
  ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Fallible j D

def Compiled (j : ℕ → ℕ) (F : Observers) :=
  ∀ r : ℕ, Fallible j (fun i ↦ predict i (j i) r (F i))

theorem first : Available (fun _ ↦ 0) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 1)]
    with i hi using ResponseFlip.exists_column i hi
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) {j : ℕ → ℕ} (hj : Available j)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled j F := by
  rw [TriangleWeak.compiled hl P F hf]
  refine forall_congr' fun r ↦ HintVote.weak hl r P F hf _ ?_
  filter_upwards [hj] with i hi using ⟨_,rate i (j i) r (F i) hi⟩

theorem full_iff (hl : regular) {j : ℕ → ℕ} (hj : Available j) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled j F :=
  ⟨fun h P F hf ↦ (compiled hl hj P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl hj P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) {j : ℕ → ℕ} (hj : Available j) (ha : Private j) :
    Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl hj).mpr fun P F hf r ↦ ?_⟩
  exact ha (FirstMask.budget (HintVote.budget r P)+1) _ fun i ↦
    built i (j i) r P _ (hf i)

theorem sufficient (hl : regular) (ha : Private (fun _ ↦ 0)) :
    Operational.Reusable noise ∧ Full := family hl first ha

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenHint
