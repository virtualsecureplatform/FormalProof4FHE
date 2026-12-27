import FormalProof4FHE.LWE.GSWOneCircularQuadraticSpaceScore

/-! # Coupled affine evaluations in the Boolean circuit model -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross shift evaluate scoreAt range freshAt fee
  plus_match minus_match single_match negligible_fee)
open NativeDouble (noise)
open ResponseEnergy (joint joint_rate joint_build)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "pub" => publicSamples k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "Wires" => HelperEntropy.signals k
local notation "S" => StoredParity.Circuit.wires k
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

def body (u : Vec) (right : Bool) (X : Obs) : Body :=
  if right then u ᵥ* X.1 - X.2 else X.2

def side (d : offer) (u : Vec) (w : Slot) (right : Bool) (X : Obs) :=
  evaluate k d (X.1-shift k u) (body k u right X + embed k w)

def pair (d : offer) (w v : Slot) (u : Vec) : Check :=
  joint (side k d u w false) (side k d u v true)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

noncomputable def perWord : Polynomial ℕ :=
  let t := (Polynomial.X+1)^2
  let a := t*(4*t+2)
  size*(t*(2*a)+a)+t*(2*a)+a+a

noncomputable def budget (P : Polynomial ℕ) : Polynomial ℕ :=
  (size+1)*rowPolynomial*(Polynomial.X+1)^2*perWord + queryPoly P

def prepare (u : Vec) (w : Slot) (right : Bool) (e : Body) (X : Obs) : Obs :=
  (X.1-shift k u,body k u right X + embed k w + e)

theorem gates (u : Vec) (w : Slot) (right : Bool) (e : Body) :
    Builds Wires (pull (prepare k u w right e) Wires) ((N+1)*M*W*perWord.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have h := input (q := modulus k) (n := N) (m := M) (w := W)
  have he : perWord.eval k = N*(W*(2*adder W)+adder W)+scaleCost W+adder W+adder W := by
    simp only [perWord,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  have hc : BatchSize Wires W (prepare k u w right e) (perWord.eval k) := by
    constructor
    · intro i j
      have hm := plus hq (h.mask i j) (constant (-(shift k u i j)))
      simp only [prepare,sub_eq_add_neg]
      exact hm.budget (by rw [he]; omega)
    intro j
    have hb : Has Wires W (fun X ↦ body k u right X j)
        (N*(W*(2*adder W)+adder W)+scaleCost W+adder W) := by
      cases right with
      | false => exact (h.body j).budget (Nat.zero_le _)
      | true =>
        have hm := sum hq (fun i (X : Obs) ↦ u i * X.1 i j)
          (fun i ↦ times hq (h.mask i j) (u i)) Finset.univ
        have hh := plus hq hm (negate hq (h.body j))
        simp only [Finset.card_univ,Fintype.card_fin,zero_add] at hh
        simp only [body,ite_true,sub_eq_add_neg]
        exact hh
    have hv := plus hq hb (constant ((embed k w) j + e j))
    simp only [add_zero] at hv
    simp only [prepare,Pi.add_apply,add_assoc]
    rw [he]
    exact hv
  exact bundle hc

theorem compiled (P : Polynomial ℕ) (d : offer) (hd : Mixture S d (P.eval k))
    (u : Vec) (w : Slot) (right : Bool) :
    Mixture Wires (side k d u w right) ((budget P).eval k) := by
  have he : (budget P).eval k = (N+1)*M*W*perWord.eval k + (queryPoly P).eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,size_eq,rowPolynomial_eval]
    rfl
  have ht : side k d u w right = fun X ↦
      tape >>= fun e ↦ NativeResize.query k d 0 (prepare k u w right e X) := by
    funext X
    simp only [side,QuadraticSpace.evaluate,prepare,NativeResize.query,add_zero]
  rw [he,ht]
  exact IntervalCover.Circuit.randomized tape (prepare k u w right) (NativeResize.query k d 0)
    (gates k u w right) (NativeResize.query_gate k d P hd 0)

noncomputable def pairBudget (P : Polynomial ℕ) := budget P + budget P + 1

theorem pair_gate (P : Polynomial ℕ) (d : offer) (hd : Mixture S d (P.eval k))
    (w v : Slot) (u : Vec) : Mixture Wires (pair k d w v u) ((pairBudget P).eval k) := by
  rw [pairBudget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact joint_build (compiled k P d hd u w false) (compiled k P d hd u v true)

theorem pair_rate (d : offer) (w v : Slot) (u : Vec) (X : Obs) :
    Pr[= true | pair k d w v u X].toReal =
      scoreAt k d (X.1-shift k u) (X.2+embed k w) *
        scoreAt k d (X.1-shift k u) (u ᵥ* X.1-X.2+embed k v) :=
  joint_rate _ _ _

theorem same (d : offer) (w v t : Slot) (u : Vec) :
    score unif (pair k d w v u) = score unif (pair k d (w+t) (v-t) u) := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,pair_rate]
  refine Fintype.expect_equiv (Equiv.subRight ((0,embed k t) : Obs)) _ _ fun X ↦ ?_
  rcases X with ⟨A,y⟩
  simp only [Equiv.subRight_apply,Prod.mk_sub_mk,sub_zero,map_add,map_sub]
  congr 2 <;> abel

theorem uniform (d : offer) (w : Slot) (u : Vec) :
    score unif (side k d u w false) = score idealView d := by
  simp only [score,side,QuadraticSpace.evaluate,body,Bool.false_eq_true,ite_false,GSWOneCircular.ideal,
    map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← HelperEntropy.exchange]
  refine Eq.trans ?_ (expectation_const tape (𝔼 X : Obs, Pr[= true | d (save X)].toReal))
  apply congrArg (expectation _)
  funext e
  refine Fintype.expect_equiv (Equiv.addRight ((-shift k u,embed k w+e) : Obs)) _ _ fun X ↦ ?_
  rcases X with ⟨A,y⟩
  simp only [sub_eq_add_neg,add_assoc]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticPair
