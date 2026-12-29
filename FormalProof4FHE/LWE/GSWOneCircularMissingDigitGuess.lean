import FormalProof4FHE.LWE.GSWOneCircularResponseFlipSecurity

/-! # A single missing public response digit and the two possible completions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MissingDigit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)

open ResponseFlip (changed)
open InPlaceTest (pulse)
open BinaryGuessCheck (signedChoice)

/-! ## Zeroing the one missing response bit and filling it in both ways -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "bitAt" => width (FreeSet.index k) - width (FreeSet.index k)/3 - width (FreeSet.index k)/3

def bit (X : Tr) : Bool :=
  if h : 0 < n then (X.2 ⟨0,h⟩).val.testBit bitAt else false

def erase (X : Tr) : Tr := if bit k X then ResponseFlip.first k X else X

def fill (X : Tr) : Tr := X + (0,pulse k)

theorem mask (X : Tr) : (erase k X).1 = X.1 := by
  unfold erase ResponseFlip.first
  split_ifs <;> rfl

theorem digit (hh : bitAt < w) (X : Tr) (c : Col) (i : ℕ) :
    ((erase k X).2 c).val.testBit i =
      if c.val = 0 ∧ bitAt = i then false else (X.2 c).val.testBit i := by
  have hn : 0 < n := Nat.zero_lt_of_lt c.isLt
  let p : Col := ⟨0,hn⟩
  have hx : c=p ↔ c.val=0 := Fin.ext_iff
  simp only [erase,bit,ResponseFlip.first,dite_eq_left hn,← show p = ⟨0,hn⟩ by rfl]
  by_cases hc : c = p
  · subst c
    by_cases hi : bitAt=i
    · subst i
      split <;> simp_all [p,ResponseFlip.digit k hh]
    split <;> simp [hi,ResponseFlip.digit k hh]
  split <;> simp [hc,mt hx.mpr hc,ResponseFlip.digit k hh]

theorem restore (hn : 0 < n) (hh : bitAt < w) (X : Tr) :
    fill k (erase k X) = if bit k X then X else ResponseFlip.first k X := by
  let p : Col := ⟨0,hn⟩
  have h (j : Col) : j = p ↔ j.val = 0 := Fin.ext_iff
  simp only [erase,bit,ResponseFlip.first,dite_eq_left hn,← show p = ⟨0,hn⟩ by rfl]
  split
  · rename_i ht
    refine Prod.ext (by simp [fill,ResponseFlip.flip]) ?_
    funext j
    by_cases hj : j = p
    · subst j
      simp only [fill,Prod.snd_add,Pi.add_apply,ResponseFlip.flip,Function.update_self,
        ResponseFlip.word k hh,ht,pulse,show p.val = 0 by rfl,↓reduceIte]
      abel
    simp [fill,ResponseFlip.flip,pulse,hj,mt (h j).mpr hj]
  · rename_i ht
    refine Prod.ext (by simp [fill,ResponseFlip.flip]) ?_
    funext j
    by_cases hj : j = p
    · subst j
      simp only [fill,Prod.snd_add,Pi.add_apply,ResponseFlip.flip,Function.update_self,
        ResponseFlip.word k hh,Bool.eq_false_iff.mpr ht,pulse,show p.val = 0 by rfl,
        Bool.false_eq_true,↓reduceIte]
    simp [fill,ResponseFlip.flip,pulse,hj,mt (h j).mpr hj]

end

/-! ## The prediction identity for an erased public response bit -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "src" => IntervalTriangle.source k
local notation "cost" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))
local notation "bitAt" => width (FreeSet.index k) - width (FreeSet.index k)/3 - width (FreeSet.index k)/3

noncomputable def correct (D : Test) (X : Tr) :=
  Pr[= bit k X | D (erase k X)].toReal

noncomputable def success (D : Test) := expectation src (correct k D)

noncomputable def bias (D : Test) := |2 * success k D - 1|

def ask (F : Test) : Test := fun X ↦ signedChoice (F (fill k X)) (F X)

theorem point (hn : 0 < n) (hh : bitAt < w) (F : Test) (X : Tr) :
    2*correct k (ask k F) X - 1 = yes (F X) - yes (F (ResponseFlip.first k X)) := by
  unfold correct ask
  rw [restore k hn hh,erase]
  cases bit k X
  · rw [IntervalCover.Circuit.Gates.Decode.complement]
    change 2*(1-yes (signedChoice (F (ResponseFlip.first k X)) (F X))) - 1 = _
    rw [CoupledVote.formula]
    ring
  change 2*yes (signedChoice (F X) (F (ResponseFlip.first k X))) - 1 = _
  rw [CoupledVote.formula]
  ring

theorem identity (hn : 0 < n) (hh : bitAt < w) (F : Test) :
    bias k (ask k F) = SumVotes.gap k (changed k) F := by
  have ht : (expectation src fun X ↦ 2*correct k (ask k F) X - 1) =
      expectation src fun X ↦ yes (F X) - yes (F (ResponseFlip.first k X)) := by
    simp only [point k hn hh]
  rw [SquaredBias.expectation_sub,expectation_const,expectation_const_mul,
    SquaredBias.expectation_sub,SumVotes.score_law] at ht
  rw [bias,success,ht,SumVotes.gap,← SumVotes.score_law k (changed k)]
  simp only [changed,map_eq_bind_pure_comp,Function.comp_def,Span.bind_E,expectation_pure]

theorem size_bound {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (ask k F) (cost+a+1) :=
  IntervalCover.Circuit.Gates.Decode.signed (SharedColumn.post_size (pulse k) h)
    (TableMoment.grow h (Nat.le_add_left _ _))

theorem efficient (P : Polynomial ℕ) (F : Test) (hf : Mixture T F (P.eval k)) :
    Mixture T (ask k F) ((FirstMask.budget P).eval k) := by
  apply TableMoment.grow (size_bound k hf)
  have h := FirstMask.bound k P
  unfold FirstMask.gates at h
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.MissingDigit
