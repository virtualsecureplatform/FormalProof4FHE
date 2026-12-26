import FormalProof4FHE.LWE.GSWOneCircularNativeProjectionNative

/-! # A circuit comparison with the original fresh GSW game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProjection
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
open NativeExtend (medium)
open NativeTranspose (times transposed exchange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeCoupled (index unwrap mirror response layout unfoldMask form joint)
open NativeTranspose (gadget point signed gadget_mul)
open Sketch (accept)

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Batch" => BatchTranscript (ZMod q) n ((n+1)*m)
variable {w : ℕ} [NeZero q]
local notation "Inputs" =>
  BatchTranscript (ZMod q) n ((n+1)*m) × BatchTranscript (ZMod q) n ((n+1)*m)
local notation "PairWires" => joint (batch q n ((n+1)*m) w)
local notation "Single" => batch q n ((n+1)*m) w

omit [NeZero q] in
theorem left {f : Batch → Q} (h : Has Single w f 0) :
    Has PairWires w (fun X : Inputs ↦ f X.1) 0 := by
  have hs : Builds PairWires (pull Prod.fst Single) 0 := .wires Set.subset_union_left
  simpa only [pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def,zero_add] using! hs.series (h.subst Prod.fst)

omit [NeZero q] in
theorem right {f : Batch → Q} (h : Has Single w f 0) :
    Has PairWires w (fun X : Inputs ↦ f X.2) 0 := by
  have hs : Builds PairWires (pull Prod.snd Single) 0 := .wires Set.subset_union_right
  simpa only [pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def,zero_add] using! hs.series (h.subst Prod.snd)

def wordCost (w : ℕ) := scaleCost w + scaleCost w + 5 * adder w

theorem has_read (hq : q = 2^w) (H : Mask) (η : Body) :
    BatchSize PairWires w (fun X : Inputs ↦ read H X + (0,η)) (wordCost w) := by
  constructor
  · intro i c
    have ha := left (q := q) (m := m) (w := w) (input.mask i (index n m (none,c)))
    have hb := right (q := q) (m := m) (w := w) (input.mask i (index n m (none,c)))
    have he := left (q := q) (n := n) (m := m) (w := w) (input.body (index n m (some i,c)))
    have hf := right (q := q) (n := n) (m := m) (w := w) (input.body (index n m (some i,c)))
    have hh := plus hq (plus hq (plus hq (plus hq ha (negate hq hb))
      (constant (-H i c))) hf) (negate hq he)
    simp only [read,Prod.fst_add,unfoldMask,Matrix.of_apply,unwrap,sub_eq_add_neg,
      Matrix.add_apply,Matrix.neg_apply,Matrix.zero_apply,add_zero]
    exact hh.budget (show _ ≤ wordCost w by unfold wordCost; omega)
  intro c
  have he := left (q := q) (n := n) (m := m) (w := w) (input.body (index n m (none,c)))
  have hf := right (q := q) (n := n) (m := m) (w := w) (input.body (index n m (none,c)))
  simp only [read,Prod.snd_add,unwrap,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
  exact (plus hq (plus hq he (negate hq hf)) (constant (η c))).budget (by unfold wordCost; omega)

end

/-! ## Relating the two advantages -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "q" => modulus k
local notation "W" => width k
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "signals" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
open IntervalCover.Circuit (randomized)

noncomputable def overhead : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let ad := w * (4*w+2)
  let t := w*(2*ad)
  (size+1)*rowPolynomial*w*(t+t+5*ad)

theorem overhead_eval : overhead.eval k = (N+1)*M*W*wordCost W := by
  simp only [overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  rfl

theorem compile (P : Polynomial ℕ) (D : offer) (h : Mixture S D (P.eval k)) :
    Mixture (joint signals) (test k D) ((overhead+P).eval k) := by
  rw [Polynomial.eval_add,overhead_eval]
  let prep := fun (η : Body) (X : Batch × Batch) ↦ save (read (H k) X + (0,η))
  refine randomized (ProbComp.sampleIID M (fresh k)) prep D ?_ h
  intro η
  have ha := has_read (show q = 2^W by unfold modulus; rfl) (H k) η
  have he : pull (prep η) S =
      pull (fun X : Batch × Batch ↦ read (H k) X + (0,η)) (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull prep
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  exact bundle ha

noncomputable def difference (D : offer) :=
  |NativeCoupled.common k (E k) (test k D) - NativeCoupled.independent k (E k) (test k D)|

theorem transferred (hk : 2 ≤ k) (D : offer) :
    |advantage g N pub (fresh k) D - difference k D| ≤ loss k +
      (|score zeroView D - score idealView D| +
        |NativeCoupled.independent k (E k) (test k D) - NativeCoupled.uniform (E k) (test k D)|) := by
  rw [uniform_eq]
  change |(|score realView D - score zeroView D|) -
    (|NativeCoupled.common k (E k) (test k D) - NativeCoupled.independent k (E k) (test k D)|)| ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub_comm _ _).le.trans (close k hk D))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)))

theorem agrees (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (D i) - difference i (D i)|) := by
  have hh := NativeCoupled.public_independent hl (overhead+P) E (fun i ↦ test i (D i))
    (fun i ↦ compile i P (D i) (hd i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add loss_small
    (negligible_ofReal_add (NativeFlip.zero_to_ideal hl P D hd) hh))
  filter_upwards [eventually_ge_atTop 2] with i hi
  exact ENNReal.ofReal_le_ofReal (transferred i hi (D i))

def Secure := ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (difference i (D i)))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (agrees hl P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [← neg_sub]
    exact neg_le_abs _
  intro hs P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hs P D hd) (agrees hl P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

/-- A bound for arbitrary efficient tests of the two public batches
would suffice. No such bound is assumed by the equivalence above. -/
theorem circular_of_all (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (D : ∀ i, NativeCoupled.Test i),
      (∀ i, Mixture (joint (batch (modulus i) (dimension i)
        ((dimension i+1)*count i) (width i))) (D i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal |NativeCoupled.common i (E i) (D i) -
        NativeCoupled.independent i (E i) (D i)|)) : Circular := by
  apply (circular_iff hl).mpr
  intro P D hd
  exact hs (overhead+P) (fun i ↦ test i (D i)) (fun i ↦ compile i _ _ (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeProjection
