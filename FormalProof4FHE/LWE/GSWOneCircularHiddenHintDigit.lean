import FormalProof4FHE.LWE.GSWOneCircularHintVoteWeak

/-! # Prediction and exact fairness when one binary linear hint is erased -/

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
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)

open SignedError (symmetric)
open PairSyndrome (hint)

open HintHole (swap)
open FirstStable (no)
open Sketch (accept)

open SingleHint (decode)
open BinaryGuessCheck (signedChoice)

/-! ## Predicting an erased binary linear hint from the full affine table -/

section

/-! ## One erased bit, two completions and the actual prediction event -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

def erase (c : Col) (h : Rows) : Rows := Function.update h c false

def fill (c : Col) (h : Rows) : Rows := Function.update h c true

def flip (c : Col) (h : Rows) : Rows := Parity.combine (HintHole.one k c) h

theorem digit (c j : Col) (h : Rows) :
    erase k c h j = if j=c then false else h j := by simp [erase,Function.update_apply]

theorem other (c j : Col) (h : Rows) :
    flip k c h j = if j=c then !(h j) else h j := by
  by_cases hj : j=c <;> simp [flip,HintHole.one,Parity.combine,hj]

theorem twice (c : Col) : Function.Involutive (flip k c) := by
  intro h
  funext j
  by_cases hj : j=c <;> simp [other,hj]

theorem completed (c : Col) (h : Rows) :
    erase k c h = (if h c then flip k c h else h) ∧
    fill k c (erase k c h) = if h c then h else flip k c h := by
  constructor <;> funext j <;> by_cases hj : j=c <;> cases he : h c <;>
    simp [digit,fill,other,hj,he]

theorem same (c : Col) (h : Rows) : erase k c (flip k c h) = erase k c h := by
  funext j
  by_cases hj : j=c <;> simp [digit,other,hj]

def check (c : Col) (D : Joint) : Joint := fun h ↦
  if h c then D (erase k c h) else no (D (erase k c h))

theorem event (c : Col) (D : Joint) (h : Rows) (X : Tr) :
    accept (check k c D h X) = Pr[= h c | D (erase k c h) X].toReal := by
  cases he : h c
  · simp only [check,he,Bool.false_eq_true,↓reduceIte,FirstStable.complement]
    rw [IntervalCover.Circuit.Gates.Decode.complement]
  simp only [check,he,↓reduceIte]
  rfl

noncomputable def success (c : Col) (D : Joint) := SingleHint.real k (check k c D)

def ask (c : Col) (F : Test) : Joint := fun h X ↦
  signedChoice (F (decode k (fill k c h) X)) (F (decode k h X))

theorem point (c : Col) (F : Test) (h : Rows) (X : Tr) :
    2*accept (check k c (ask k c F) h X) =
      accept (F (decode k h X)) + 1 - accept (F (swap k c (decode k h X))) := by
  have ht : decode k (flip k c h) X = swap k c (decode k h X) :=
    (HintHole.compose k h (HintHole.one k c) X).symm
  rw [event,ask,(completed k c h).2,(completed k c h).1]
  cases h c
  · rw [IntervalCover.Circuit.Gates.Decode.complement]
    change 2*(1-yes (signedChoice (F (decode k (flip k c h) X)) (F (decode k h X)))) = _
    rw [CoupledVote.formula,ht]
    unfold yes Sketch.accept
    ring
  change 2*yes (signedChoice (F (decode k h X)) (F (decode k (flip k c h) X))) = _
  rw [CoupledVote.formula,ht]
  unfold yes Sketch.accept
  ring

end

end

/-! ## An exact reference probability for a fresh hint bit -/

section

/-! ## The erased prediction is exactly fair after replacing just the target bit -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

theorem paired (c : Col) (D : Joint) (h : Rows) (X : Tr) :
    accept (check k c D h X) + accept (check k c D (flip k c h) X) = 1 := by
  simp only [check,same,other,↓reduceIte]
  cases h c <;> simp [FirstStable.complement,add_sub_cancel]

theorem pair (μ : ProbComp Tr) (c : Col) (D : Joint) (h : Rows) :
    score μ (check k c D h) + score μ (check k c D (flip k c h)) = 1 := by
  simp only [score,PartialSearch.event,← expectation_add]
  exact (congrArg (expectation μ) (funext (paired k c D h))).trans (expectation_const _ _)

theorem fresh (μ : ProbComp Tr) (c : Col) (D : Joint) (h : Rows) :
    (𝔼 a : Bool, score μ (check k c D (Function.update h c a))) = 1/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  have hx : flip k c (erase k c h) = fill k c h := by
    funext j
    by_cases hj : j=c <;> simp [fill,digit,other,hj]
  have hh := pair k μ c D (erase k c h)
  rw [hx] at hh
  unfold erase fill at hh
  linarith

theorem uniform (μ : ProbComp Tr) (c : Col) (D : Joint) :
    (𝔼 h, score μ (check k c D h)) = 1/2 := by
  have hh := Fintype.expect_equiv ((twice k c).toPerm _) (fun h ↦ score μ (check k c D (flip k c h)))
    (fun h ↦ score μ (check k c D h)) (fun _ ↦ rfl)
  have hp : (𝔼 h, (score μ (check k c D h) + score μ (check k c D (flip k c h)))) = 1 := by
    simp only [pair,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_add_distrib,hh] at hp
  linarith

theorem ideal (c : Col) (D : Joint) : SingleHint.uniform k (check k c D) = 1/2 :=
  uniform k coin c D

theorem blind (c : Col) (D : Joint) : SingleHint.blind k (check k c D) = 1/2 := by
  unfold SingleHint.blind
  rw [Finset.expect_comm]
  have hh (h : Rows) (s : Ks) : (𝔼 u, SingleHint.answer k s h (check k c D u)) = 1/2 := by
    let μ := (fun X ↦ X + SingleHint.hidden k h) <$> Tangent.Twin.fixed sym n s
    simpa only [μ,SingleHint.answer,score,map_eq_bind_pure_comp,Function.comp_apply,
      bind_assoc,LawfulMonad.pure_bind] using uniform k μ c D
  refine (Finset.expect_congr rfl fun h _ ↦ ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  rw [Finset.expect_comm]
  simp only [hh,Finset.expect_const Finset.univ_nonempty]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenHint
