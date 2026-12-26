import FormalProof4FHE.LWE.GSWOneCircularNativePadBaseline

/-! # Circuit bound and reduction to the shifted hint versus uniform -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePad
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

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "W" => width k
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
local notation "Wires" => HelperEntropy.signals k

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "wordFee" =>
  scaleCost W + (m*(scaleCost W + adder W) + scaleCost W) + adder W + adder W + adder W
local notation "wordIn" => HelperEntropy.Observation k → Fin (count k) → ZMod (modulus k)

theorem cross_size (C : Cmat) (f : wordIn) (hf : ∀ j, Has Wires W (fun X ↦ f X j) 0)
    (c : Fin M) :
    Has Wires W (fun X ↦ cross k C (f X) c) (m*(scaleCost W + adder W)) := by
  have hq : q = 2^W := by unfold modulus; rfl
  unfold cross
  cases h : field k c with
  | none => exact (constant _).budget (Nat.zero_le _)
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hl : l.val < a
    · simp only [ite_eq_left hl]
      exact (constant _).budget (Nat.zero_le _)
    simp only [ite_eq_right hl]
    have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq
      (fun r X ↦ (coeff k C i l r:Q) * f X (helper k j r))
      (fun r ↦ times hq (hf (helper k j r)) (coeff k C i l r)) Finset.univ
    simpa only [Finset.card_univ,Fintype.card_fin,zero_add,scaleCost] using ht

theorem word_size (C : Cmat) (f : wordIn) (hf : ∀ j, Has Wires W (fun X ↦ f X j) 0)
    (c : Fin M) (x y : Q) :
    Has Wires W (fun X ↦ transform k C (f X) c + x + y) wordFee := by
  have hq : q = 2^W := by unfold modulus; rfl
  have hv : Has Wires W (fun X ↦ stretch k (f X) c) (scaleCost W) := by
    cases h : low k c
    · simp only [stretch,h,Bool.false_eq_true,ite_false]
      exact (hf c).budget (Nat.zero_le _)
    simp only [stretch,h,ite_true]
    exact (times hq (hf c) (D:Q)).budget (by unfold scaleCost; omega)
  have ht := plus hq (plus hq (plus hq hv (negate hq (cross_size k C f hf c)))
    (constant x)) (constant y)
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,row,Pi.sub_apply,sub_eq_add_neg]
  simpa only [add_zero] using ht

def gateCount (k : ℕ) := (dimension k+1)*count k*width k*
  (scaleCost (width k) + (length k*(scaleCost (width k) + adder (width k)) +
    scaleCost (width k)) + adder (width k) + adder (width k) + adder (width k))

theorem input_gates (C : Cmat) (h : Vec) (L : Low) (f : Body) :
    Builds Wires (pull (fun X ↦ save (convert k C h L f X)) S) (gateCount k) := by
  have hi : BatchSize Wires W (fun X ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have hb : BatchSize Wires W (convert k C h L f) wordFee := by
    constructor
    · intro i c
      exact word_size k C (fun X ↦ X.1 i) (hi.mask i) c
        ((markBatch k (disclosed k h)).1 i c) (fill k L i c)
    intro c
    exact word_size k C Prod.snd hi.body c ((markBatch k (disclosed k h)).2 c) (f c)
  have hp : pull (fun X ↦ save (convert k C h L f X)) S = pull (convert k C h L f) Wires := by
    unfold StoredParity.Circuit.wires stored pull HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [hp]
  exact bundle hb

end

/-! ## The equivalent comparison against an independent uniform transcript -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def overheadGates : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X + 1)^2
  let r := size * (3*(Polynomial.X + 1))
  let u := w * (4*w+2)
  let v := w * (2*u)
  (size+1)*rowPolynomial*w*(v + (r*(v+u)+v) + u + u + u)

theorem gates_le : gateCount k ≤ overheadGates.eval k := by
  simp only [gateCount,overheadGates,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    size_eq,rowPolynomial_eval,length,scaleCost,adder,width,scale]
  have hx : depth k ≤ 3*(k+1) := min_le_right _ _
  gcongr

def tape : ProbComp (Low × (Body)) := do
  let L ← $ᵗ Low
  let f ← iid
  return (L,f)

def prepare (C : Cmat) (h : Vec) (y : Low × (Body)) (X : Obs) :=
  save (convert k C h y.1 y.2 X)

theorem test_size (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k)) :
    Fits k (test k d) ((overheadGates+P).eval k) := by
  intro C h
  have he : slice k (test k d) C h =
      fun X ↦ tape k >>= fun y ↦ d (prepare k C h y X) := by
    funext X
    simp only [slice,test,trial,prepare,tape,bind_assoc,LawfulMonad.pure_bind]
  rw [he,Polynomial.eval_add]
  exact IntervalCover.Circuit.randomized _ _ _
    (fun y ↦ (input_gates k C h y.1 y.2).budget (gates_le k)) hd

theorem test_efficient (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P) :
    Efficient (fun i ↦ test i (d i)) (overheadGates+P) := fun i ↦ test_size i _ P (hd i)

theorem circular_iff_uniform (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal
        |score (sample i id) (test i (d i)) - score ($ᵗ Sample i) (test i (d i))|) := by
  rw [circular_iff]
  constructor
  · intro h P d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd)
      (ordinary hl _ _ (test_efficient P d hd)))
    intro i
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  intro h P d hd
  refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd)
    (ordinary hl _ _ (test_efficient P d hd)))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (sample i (plain i)) (test i (d i)))]
  exact abs_sub_le _ _ _

/-- A sufficient version without restricting the public comparison to
the specified postprocessing. No such hypothesis is needed by ordinary. -/
theorem circular_of_uniform (hl : Hard dimension)
    (h : ∀ (P : Polynomial ℕ) (F : ∀ i, Test i), Efficient F P →
      negligible (fun i ↦ ENNReal.ofReal
        |score (sample i id) (F i) - score ($ᵗ Sample i) (F i)|)) : Circular :=
  (circular_iff_uniform hl).mpr (fun P d hd ↦ h _ _ (test_efficient P d hd))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad
