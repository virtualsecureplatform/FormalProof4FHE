import FormalProof4FHE.LWE.GSWOneCircularFirstMaskDistribution

/-! # One mask bit for the full interval key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstMask
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux rounds)
open IntervalTriangle (Table signals)
open IntervalBits (bitAt)
open Sketch (accept)

/-! ## Gates for reading a mask digit and translating a row -/

section

variable {k d n : ℕ}
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)

variable (i : Fin d) (c : Fin n) (j : ℕ)
local notation "W" => width k
local notation "cost" => scaleCost (width k) + adder (width k)

def price (d n w : ℕ) := (d+1)*n*w*(scaleCost w + adder w)

def gates (d n w a : ℕ) := 2 * (price d n w + (price d n w + a) + 1) + 3

theorem subtract (C : As) : BatchSize S W (remove i C) (cost) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro x y
    exact (plus hq (input.mask x y) (constant (C x y))).budget (by omega)
  intro y
  simp only [remove,sub_eq_add_neg]
  exact (plus hq (input.body y) (negate hq (input.mask i y))).budget (by omega)

theorem plus_size (B : Tr) : BatchSize S W (fun X ↦ X+B) (cost) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro x y
    exact (plus hq (input.mask x y) (constant (B.1 x y))).budget (by omega)
  intro y
  exact (plus hq (input.body y) (constant (B.2 y))).budget (by omega)

theorem wire (hj : j < W) : digit i c j ∈ S := by
  refine ⟨(some i,c,⟨j,hj⟩),?_⟩
  funext X
  simp only [bit,word,digit,bitAt,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]

theorem build {a : ℕ} (hj : j < W) {F : Test} (hf : Mixture S F (price d n W + a)) :
    Mixture S (check i c j F) (gates d n W a) := by
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := hf
  let g := fun X : Tr ↦ X + addBody c j
  refine ⟨I,hI,p,fun t X ↦ if digit i c j X then !f t (g X) else f t X,hp,ht,?_,?_⟩
  · intro t
    have h := (hs t).subst g
    rw [show pull g {f t} = {f t ∘ g} from Set.image_singleton] at h
    have hv : Builds S {f t ∘ g} (price d n W + (price d n W + a)) :=
      .series (bundle (plus_size (addBody c j))) h
    rw [gates,two_mul]
    exact NativeOrientation.mux (wire i c j hj)
      (.series hv (.gate rfl rfl (fun u _ ↦ !u))) ((hs t).budget (by omega))
  intro X
  have hh (v : Bool) : accept (pure (!v)) = 1 - accept (pure v) := by
    cases v <;> simp [Sketch.accept]
  cases h : digit i c j X <;>
    simp [check,h,FirstStable.complement,he,hh,mul_sub,Finset.sum_sub_distrib,ht,g]

theorem efficient {a : ℕ} (hj : j < W) (C : As) (F : Test) (hf : Mixture S F a) :
    Mixture S (test i c j C F) (gates d n W a) := by
  let h := fun r : Bool ↦ if r then check i c j F else check i c j (F ∘ remove i C)
  refine JointCompression.mixture ($ᵗ Bool) (D := h) ?_
  intro r
  cases r
  · exact build i c j hj (NativeCoupled.compose _ (bundle (subtract i C)) hf)
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := hf
  exact build i c j hj ⟨I,hI,p,f,hp,ht,fun t ↦ (hs t).budget (by omega),he⟩

end

/-! ## The first mask digit of the short interval table -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "N" => dimension k
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "T" => Nat.choose (aux k) 2
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "src" => IntervalTriangle.source k
local notation "offer" => ViewObserver k
local notation "E₀" => Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k)

noncomputable def budget (P : Polynomial ℕ) :=
  let x := (Polynomial.X + 1)^2
  let a := x * (4*x + 2)
  let z := (size+1)*size^2*x*(x*(2*a)+a)
  2*(z+(z+P)+1)+3

theorem bound (P : Polynomial ℕ) :
    gates d T w (P.eval k) ≤ (budget P).eval k := by
  have he : (budget P).eval k = gates N (N^2) W (P.eval k) := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  rw [he]
  have hd : d ≤ N := IntervalTriangle.room k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have hw : w ≤ W := (IntervalTriangle.widths k).2.2
  unfold gates price scaleCost adder
  gcongr

theorem fits (hr : 1 ≤ rounds k) : b < w := by
  have hx : 1 ≤ J := by
    rw [FreeSet.index,Nat.le_sqrt]
    exact Nat.mul_pos ((Nat.log_le_self 2 _).trans' hr) hr
  have hw : 4 ≤ w := Nat.pow_le_pow_left (Nat.succ_le_succ hx) 2
  omega

noncomputable def reader (i : D) (c : ix) (F : Test) :=
  test i c b (Classical.choose (translation (k := J) i b)) F

noncomputable def bias (i : D) (c : ix) (F : Test) := gap i c b src F

theorem exact_gap (hr : 1 ≤ rounds k) (i : D) (c : ix) (F : Test) :
    2 * bias k i c (reader k i c F) = FirstPair.gap k c F :=
  formula i c b (Classical.choose_spec (translation (k := J) i b)) (fits k hr) (narrow J) F

theorem reader_cost (hr : 1 ≤ rounds k) (P : Polynomial ℕ) (i : D) (c : ix)
    (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    Mixture (signals k) (reader k i c F) ((budget P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := efficient i c b (fits k hr)
    (Classical.choose (translation (k := J) i b)) F hf
  exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hs t).budget (bound k P),he⟩

def Only (F : offer) (δ : ℝ) := ∀ (e : E₀) (i : D) (c : ix), i.val = 0 → c.val = 0 →
  bias k i c (reader k i c (FirstPair.compiled k e F)) ≤ δ

end

end

/-! ## An equivalent comparison changing just one public mask digit -/

section

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ F : ViewObserver k,
      Mixture (StoredParity.Circuit.wires k) F (P.eval k) → Only k F (δ k)

def All := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ F : Table k → ProbComp Bool,
      Mixture (signals k) F (P.eval k) →
        ∀ (i : Fin (aux k)) (c : Fin ((aux k).choose 2)), i.val = 0 → c.val = 0 → bias k i c F ≤ δ k

theorem first_iff : FirstPair.One ↔ One := by
  constructor
  · intro ht P
    obtain ⟨δ,hd,hv⟩ := ht P
    refine ⟨δ,hd,?_⟩
    filter_upwards [hv,FreeSet.ready] with k hk hr
    refine ⟨hk.1,?_⟩
    intro F hf e i c _ hc
    have hh := hk.2 F hf e c hc
    rw [← exact_gap k hr.2.1 i] at hh
    linarith [hk.1]
  intro ht P
  obtain ⟨δ,hd,hv⟩ := ht P
  refine ⟨_,negligible_ofReal_add hd hd,?_⟩
  filter_upwards [hv,FreeSet.ready] with k hk hr
  refine ⟨add_nonneg hk.1 hk.1,?_⟩
  intro F hf e c hc
  obtain ⟨x,_,_,_⟩ := Triangle.covers c
  let i : Fin (aux k) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩
  rw [← exact_gap k hr.2.1 i,two_mul]
  exact add_le_add (hk.2 F hf e i c rfl hc) (hk.2 F hf e i c rfl hc)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem full_iff (hl : regular) : Full ↔ One := (FirstPair.full_iff hl).trans first_iff

theorem to_first (hs : All) : FirstPair.All := by
  intro P
  obtain ⟨δ,hd,hv⟩ := hs (budget P)
  refine ⟨_,negligible_ofReal_add hd hd,?_⟩
  filter_upwards [hv,FreeSet.ready] with k hk hr
  refine ⟨add_nonneg hk.1 hk.1,?_⟩
  intro F hf c hc
  obtain ⟨x,_,_,_⟩ := Triangle.covers c
  let i : Fin (aux k) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩
  have hh := hk.2 _ (reader_cost k hr.2.1 P i c F hf) i c rfl hc
  rw [← exact_gap k hr.2.1 i,two_mul]
  exact add_le_add hh hh

theorem all (hl : regular) (hs : All) : Full := FirstPair.all hl (to_first hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstMask
