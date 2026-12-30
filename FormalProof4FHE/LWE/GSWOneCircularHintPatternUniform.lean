import FormalProof4FHE.LWE.GSWOneCircularHintPatternOffsets

/-! # Uniform bounds for every incorrect fixed completion of the hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintPattern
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

open SignedError (symmetric)

open EdgeReflection (reflect)

/-! ## Simultaneous estimates for every nonempty pattern and every marked coordinate -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "fee" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

def Bound (r : ℕ) (F : offer) (δ : ℝ) :=
  ∀ c : Col,
    1 - HintVote.good k c r F ≤ 1 - TriangleWeak.outcome k r F + δ ∧
    ∀ p : Rows, p c = true →
      score quad (HintVote.votes k c r F ∘ reflect k p) ≤
        2 * (1 - TriangleWeak.outcome k r F + δ)

theorem limits (r : ℕ) (F : offer) :
    HintVote.target k r F ≤ 1 ∧ 0 ≤ HintVote.reference k r F := by
  have h : SumVotes.left k r F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have u : SumVotes.right k r F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  unfold HintVote.target HintVote.reference HintVote.direct
  split <;> constructor <;> linarith [h.1,h.2,u.1,u.2]

theorem finite (P : Polynomial ℕ) (r : ℕ) (F : offer)
    (hf : Mixture T (TriangleWeak.reader k r F) (P.eval k))
    {δ ε : ℝ} (hc : fee ((FirstMask.budget (FirstMask.budget (FirstMask.budget P))).eval k) δ)
    (hp : 0 ≤ δ) (hm : HintHole.Close k r F ε) :
    Bound k r F (ε + (SampleTest.charge k + (δ+δ))) := by
  intro c
  have hu := limits k r F
  have hi := HintVote.difference k r F
  have hn : 0 ≤ SampleTest.charge k := by unfold SampleTest.charge Reduction.loss; positivity
  constructor
  · linarith [(HintVote.correct k hm c),hu.2]
  intro p h
  let D : Bool → Test := fun a ↦ HintVote.branch k c r F a ∘ reflect k p
  have hh (a : Bool) :
      |score quad (D a) - HintVote.reference k r F| ≤ SampleTest.charge k + (δ+δ) := by
    have hw (G : Test) (x : Bool) :
        HintVote.orient x G ∘ reflect k p = HintVote.orient x (G ∘ reflect k p) := by
      cases x <;> rfl
    unfold D
    rw [HintVote.branch,hw,HintVote.decision,HintVote.reference,HintVote.deviation]
    exact unmatched k P hf hc p c h a
  have he := (abs_nonneg _).trans ((hm c).2 false)
  exact (HintVote.upper quad D).trans
    (by linarith [(abs_le.mp (hh false)).2,(abs_le.mp (hh true)).2,hu.1])

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (r : ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, Bound i r (F i) (δ i) := by
  let Q := TriangleWeak.budget r P
  obtain ⟨δ,hp,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl
    (FirstMask.budget (FirstMask.budget (FirstMask.budget Q)))
  obtain ⟨ε,he,hm⟩ := HintHole.uniform hl r P F hf
  refine ⟨_,negligible_ofReal_add he
    (negligible_ofReal_add SampleTest.small (negligible_ofReal_add hd hd)),?_⟩
  filter_upwards [hm] with i hi using
    finite i Q r _ (TriangleWeak.efficient i r P _ (hf i)) (hc i) (hp i) hi

end FormalProof4FHE.LWE.GSWOneCircular.HintPattern
