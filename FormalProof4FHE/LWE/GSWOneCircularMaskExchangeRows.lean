import FormalProof4FHE.LWE.GSWOneCircularEndpointGatesSecurity

/-! # Moving the read constraint from responses to one native mask row -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MaskExchange

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open AdaptiveProjection (Model translated_bound)
open ReadGates (work Flags)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
  (BatchSize input negate scaleCost bundle Has)

/-! ## Exchanging a response with a mask row at a fixed secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "Pos" => Fin (dimension k)
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "raw" => fun v : StoredParity.Circuit.View k ↦
  readView (native k) (maskingView (native k) v)

def swap (j : Pos) (X : obs) : obs :=
  ((fun i c ↦ if i = j then -X.2 c else X.1 i c),-X.1 j)

def change (j : Pos) (v : View) : View := save (swap k j (raw v))

theorem on_save (j : Pos) (X : obs) : change k j (save X) = save (swap k j X) := by
  simp only [change,readView_storeTranscript]

theorem involution (j : Pos) : Function.Involutive (swap k j) := by
  rintro ⟨A,y⟩
  apply Prod.ext
  · ext i c
    by_cases h : i = j <;> simp [swap,h]
  funext c
  simp [swap]

theorem inner (j : Pos) (s : Ks) (hj : s j = true) (X : obs) :
    binaryEmbed s ᵥ* (swap k j X).1 - binaryEmbed s ᵥ* X.1 = -X.2 - X.1 j := by
  rw [← vecMul_sub]
  funext c
  rw [vecMul_apply,dotProduct,Finset.sum_eq_single j]
  · change (binaryEmbed s j : Q) * ((swap k j X).1 j c - X.1 j c) = _
    simp [binaryEmbed,hj,swap]
  · intro i _ hi
    change (binaryEmbed s i : Q) * ((swap k j X).1 i c - X.1 i c) = 0
    simp [swap,hi]
  simp

def sample (s : Ks) (v : Y) (A : Mask) : obs := (A,binaryEmbed s ᵥ* A + v)

def shiftAt (j : Pos) (s : Ks) (v : Y) (A : Mask) := (swap k j (sample k s v A)).1

theorem exact_sample (j : Pos) (s : Ks) (hj : s j = true) (v : Y) (A : Mask) :
    swap k j (sample k s v A) = sample k s v (shiftAt k j s v A) := by
  refine Prod.ext rfl ?_
  change -A j = binaryEmbed s ᵥ* (shiftAt k j s v A) + v
  have hh := inner k j s hj (sample k s v A)
  change binaryEmbed s ᵥ* shiftAt k j s v A - binaryEmbed s ᵥ* A =
    -(binaryEmbed s ᵥ* A + v) - A j at hh
  rw [sub_eq_iff_eq_add.mp hh]
  abel

theorem permutation (j : Pos) (s : Ks) (hj : s j = true) (v : Y) :
    Function.Bijective (shiftAt k j s v) := by
  have hi : Function.Involutive (shiftAt k j s v) := by
    intro A
    change (swap k j (sample k s v (shiftAt k j s v A))).1 = _
    rw [← exact_sample k j s hj,involution k j _]
    rfl
  exact hi.bijective

theorem body (j : Pos) (s : Ks) (hj : s j = true) (v : Y) (D : offer) :
    adj (D ∘ change k j) s v = adj D s v := by
  unfold observeBody Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (permutation k j s hj (u+v))]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  apply congrArg evalDist
  apply congrArg D
  apply congrArg (storeTranscript (native k))
  simp only [readView_storeTranscript]
  change swap k j ((A,binaryEmbed s ᵥ* A + u) + ((0,v):obs)) =
    ((shiftAt k j s (u+v) A,binaryEmbed s ᵥ* shiftAt k j s (u+v) A + u) + ((0,v):obs))
  simp only [Prod.mk_add_mk,add_zero,add_assoc]
  exact exact_sample k j s hj (u+v) A

theorem observe_eq (j : Pos) (s t : Ks) (hj : s j = true) (D : offer) :
    fix (D ∘ change k j) s t = fix D s t := by
  rw [NativeHints.observe_body,NativeHints.observe_body,body k j s hj]

end

/-! ## Compiling the signed exchange on stored inputs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "W" => width k

local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)
local notation "raw" => fun v : StoredParity.Circuit.View k ↦
  readView (native k) (maskingView (native k) v)
local notation "M" => count k
local notation "Wire" => StoredParity.Circuit.wires k
local notation "inputBits" => batch (modulus k) (dimension k) (count k) (width k)

def price := (N+1)*M*W*scaleCost W

theorem prepare (j : Pos) : BatchSize inputBits W (swap k j) (scaleCost W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i c
    by_cases h : i = j
    · simp only [swap,h,ite_true]
      exact (negate hq (input.body c)).budget (by omega)
    simp only [swap,ite_eq_right h]
    exact (input.mask i c).budget (Nat.zero_le _)
  intro c
  exact (negate hq (input.mask j c)).budget (by omega)

theorem gates (j : Pos) : Builds Wire (pull (change k j) Wire) (price k) := by
  have he := (bundle (prepare k j)).subst raw
  have hh : pull (change k j) Wire = pull raw (pull (swap k j) inputBits) := by
    unfold StoredParity.Circuit.wires stored pull change
    rw [Set.image_image,Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [hh]
  exact he

theorem compile (j : Pos) {f : View → Bool} {a : ℕ} (h : Builds Wire {f} a) :
    Builds Wire {fun v ↦ f (change k j v)} (price k + a) := by
  have hs := h.subst (change k j)
  rw [show pull (change k j) {f} = {fun v ↦ f (change k j v)} from Set.image_singleton] at hs
  exact (gates k j).series hs

theorem mixture (j : Pos) {a : ℕ} {D : offer} (h : Mixture Wire D a) :
    Mixture Wire (D ∘ change k j) (price k + a) := by
  obtain ⟨I,hI,p,f,hp,hn,hf,he⟩ := h
  exact ⟨I,hI,p,fun i v ↦ f i (change k j v),hp,hn,fun i ↦ compile k j (hf i),
    fun v ↦ he (change k j v)⟩

theorem flags (j : Pos) {b : ℕ} {G : SetView} (h : Flags k G b) :
    Flags k (G ∘ change k j) (price k + b) :=
  fun u ↦ compile k j (h u)

noncomputable def cost : Polynomial ℕ :=
  let wordSize : Polynomial ℕ := (Polynomial.X + 1)^2
  (size+1)*rowPolynomial*wordSize*(wordSize*(2*(wordSize*(4*wordSize+2))))

theorem cost_eval : cost.eval k = price k := by
  simp only [cost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval,size_eq,
    price,scaleCost,adder]
  rfl

end

/-! ## Stable read records in each mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "Graph" => Pairs (dimension k)
local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)
local notation "Wire" => StoredParity.Circuit.wires k

local notation "Maps" => Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k)
local notation "row" => publicColumn (native k) (n := N) (p := Pub)

def Match (j : Pos) (G : Graph) (X Z : obs) :=
  X.2 = Z.2 ∧ (∀ i, i ≠ j → X.1 i = Z.1 i) ∧
    (∀ c : Fin Pub, X.1 j (row c) = Z.1 j (row c)) ∧
    (∀ (i : Pos) (b : Dig), X.1 j (levelRow k (i,0) b) = Z.1 j (levelRow k (i,0) b)) ∧
    (∀ (i : Pos) (b : Dig), X.1 j (levelRow k (i,i.succ) b) =
      Z.1 j (levelRow k (i,i.succ) b)) ∧
    ∀ (i l : Pos) (h : i ≠ l) (b : Dig), Triangle.slot i l h ∈ G →
      X.1 j (levelRow k (i,l.succ) b) = Z.1 j (levelRow k (i,l.succ) b)

def Tracks (G : Maps) (D : offer) :=
  ∀ (j : Pos) (X Z : obs), Match k j (G j (save X)) X Z →
    (∀ i, G i (save X) = G i (save Z)) ∧ test k D X = test k D Z

theorem exchanged (j : Pos) {G : Graph} {X Z : obs} (h : NativeRecord.Agree k G X Z) :
    Match k j G (swap k j X) (swap k j Z) := by
  obtain ⟨hm,hp,hb,hd,hh⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [swap,hm]
  · intro i hi
    simp only [swap,ite_eq_right hi,hm]
  · intro c
    simp only [swap,ite_true,hp]
  · intro i b
    simp only [swap,ite_true,hb]
  · intro i b
    simp only [swap,ite_true,hd]
  intro i l h b hg
  simp only [swap,ite_true,hh i l h b hg]

theorem records {G : Maps} {D : offer} (h : Tracks k G D) (j : Pos) :
    Records k (G j ∘ change k j) (D ∘ change k j) := by
  intro X Z hx
  simp only [Function.comp_apply,on_save] at hx
  obtain ⟨ha,hb⟩ := h j _ _ (exchanged k j hx)
  simp only [Function.comp_apply,on_save,test] at hb ⊢
  exact ⟨ha j,hb⟩

noncomputable def slice (j : Pos) (D : offer) :=
  𝔼 s, if s j = true then |fix D s s - fix D s (blank k)| else (0:ℝ)

theorem slice_le (j : Pos) (D : offer) :
    slice k j D ≤ ReadFilter.gap k (D ∘ change k j) := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  next h => rw [observe_eq k j _ _ h,observe_eq k j _ _ h]
  exact abs_nonneg _

def Uniform (a b : ℕ) (ε : ℝ) :=
  ∀ (G : SetView) (D : offer), Mixture Wire D a → Flags k G b → Records k G D →
    EndpointGates.Reads k G D → ReadFilter.gap k D ≤ ε

theorem one {a b : ℕ} {ε : ℝ} (hu : Uniform k (price k+a) (price k+b) ε)
    {G : Maps} {D : offer} (h : Tracks k G D) (j : Pos) (hd : Mixture Wire D a)
    (hf : Flags k (G j) b) (hl : EndpointGates.Reads k (G j) D) :
    slice k j D ≤ ε :=
  (slice_le k j D).trans (hu _ _ (mixture k j hd) (flags k j hf)
    (records k h j) (fun x ↦ hl (change k j x)))

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskExchange
