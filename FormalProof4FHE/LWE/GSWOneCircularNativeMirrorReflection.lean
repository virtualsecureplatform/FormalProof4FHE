import FormalProof4FHE.LWE.GSWOneCircularNativeCliqueSecurity

/-! # A public change of variables complementing the secret in a fresh GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open NativeClique (addPair outcome)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## The affine difference between complementary GSW keys -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "fullVec" => binaryEmbed («R» := ZMod (modulus k)) (fun _ : Fin (dimension k) ↦ true)

def invert : Ks ≃ Ks where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem invert_bits (s : Ks) :
    (binaryEmbed (invert k s) : Fin N → R) = fullVec - binaryEmbed s := by
  funext i
  cases h : s i <;> simp [binaryEmbed,invert,h]

theorem term (m : Monomial N) (a : R) :
    Fits (fun _ : Ks ↦ True) (fun s ↦
      a * monomialValue m (binaryEmbed s) -
      a * monomialValue m (binaryEmbed (invert k s))) := by
  cases m with
  | zero =>
    apply Fits.congr (NativeXor.constant (0:R))
    intro s _
    simp [monomialValue]
  | linear i =>
    apply Fits.congr (((bit i).sub ((NativeXor.constant (1:R)).sub (bit i))).mul a)
    intro s _
    rw [invert_bits]
    simp only [monomialValue,Pi.sub_apply]
    simp [val,binaryEmbed,mul_sub]
  | quadratic i j =>
    apply Fits.congr ((((bit i).add (bit j)).sub (NativeXor.constant (1:R))).mul a)
    intro s _
    rw [invert_bits]
    simp only [monomialValue,Pi.sub_apply]
    simp only [val,binaryEmbed,ite_true]
    ring

theorem affine :
    ∃ (D : Mask) (v : Body), ∀ s : Ks,
      Q s - Q (invert k s) = binaryEmbed s ᵥ* D + v := by
  choose a t ha using fun c ↦ term k (gshape c) (gwt c)
  refine ⟨Matrix.of (fun i c ↦ a c i),t,?_⟩
  intro s
  funext c
  exact ha c s trivial

noncomputable def coeff : Mask := (affine k).choose

noncomputable def offset : Body := (affine k).choose_spec.choose

theorem difference (s : Ks) :
    Q s - Q (invert k s) = binaryEmbed s ᵥ* coeff k + offset k :=
  (affine k).choose_spec.choose_spec s

noncomputable def turn (x : Raw) : Raw :=
  (-coeff k - x.1, x.2 - fullVec ᵥ* x.1 + offset k)

def linear (z : Raw) : Raw :=
  (-z.1, z.2 - fullVec ᵥ* z.1)

theorem transport (x z : Raw) : turn k (x + z) = turn k x + linear k z := by
  simp only [turn,linear,Prod.fst_add,Prod.snd_add,vecMul_add,Prod.mk_add_mk]
  congr 1 <;> abel

theorem point (s : Ks) (A : Mask) (e : Body) :
    turn k (A,binaryEmbed s ᵥ* A + Q s + e) =
    (-coeff k - A, binaryEmbed (invert k s) ᵥ* (-coeff k - A) + Q (invert k s) + e) := by
  have h := difference k (invert k s)
  rw [show invert k (invert k s) = s from (invert k).left_inv s] at h
  have ht := eq_add_of_sub_eq h
  simp only [turn,vecMul_sub,vecMul_neg,ht,invert_bits,sub_vecMul]
  congr 1
  abel

end

/-! ## A polynomial circuit for reflecting a stored key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "S" => StoredParity.Circuit.wires k
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "O" => StoredParity.Circuit.View k
local notation "W" => width k

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def reflect (f : ViewObserver k) : ViewObserver k :=
  fun Y ↦ f (save (turn k (readRaw Y)))

theorem reflect_save (f : ViewObserver k) (x : Raw) :
    reflect k f (save x) = f (save (turn k x)) := by
  simp only [reflect,unpack,readView_storeTranscript]

def word (i : ℕ) :=
  dimension i * adder (width i) + scaleCost (width i) + adder (width i) + adder (width i)

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (size+1)*rowPolynomial*w*(size*a+w*(2*a)+a+a) + P

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = (N+1)*M*W*word k + P.eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem built : BatchSize S W (fun Y : O ↦ turn k (readRaw Y)) (word k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := NativeHints.load_size k
  constructor
  · intro i j
    have h := plus hq (constant (-coeff k i j)) (negate hq (hu.mask i j))
    simp only [zero_add] at h
    simp only [turn,sub_eq_add_neg]
    exact h.budget (by unfold word; omega)
  intro j
  have hs := sum hq (fun i Y ↦ (readRaw Y).1 i j) (fun i ↦ hu.mask i j) Finset.univ
  have h := plus hq (plus hq (hu.body j) (negate hq hs)) (constant (offset k j))
  simpa only [turn,Pi.add_apply,Pi.neg_apply,vecMul,dotProduct,binaryEmbed,ite_true,
    one_mul,sub_eq_add_neg,Finset.card_univ,Fintype.card_fin,zero_add,add_zero,word] using h

theorem gates (P : Polynomial ℕ) (f : ViewObserver k) (hf : Mixture S f (P.eval k)) :
    Mixture S (reflect k f) ((budget P).eval k) := by
  let X := fun Y : O ↦ turn k (readRaw Y)
  let G := fun Y ↦ save (X Y)
  have he : pull G S = pull X (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds S (pull G S) ((N+1)*M*W*word k) := by
    rw [he]
    exact bundle (built k)
  rw [budget_eval]
  obtain ⟨I,inst,μ,u,hp,h1,hu,ha⟩ := hf
  refine ⟨I,inst,μ,fun i ↦ u i ∘ G,hp,h1,?_,fun Y ↦ ha (G Y)⟩
  intro i
  have hr := (hu i).subst G
  rw [show pull G {u i} = {u i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

end

/-! ## Symmetry of genuine stored keys and the action on translations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

local notation "fullVec" => binaryEmbed («R» := ZMod (modulus k)) (fun _ : Fin (dimension k) ↦ true)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

noncomputable def value (f : ViewObserver k) (z : Raw) := score realView (shifted k f z)

theorem value_zero (f : ViewObserver k) : value k f 0 = score realView f := by
  rw [NativeClique.real_eq,← NativeClique.applied]
  rfl

theorem value_body (f : ViewObserver k) (z : Body) : value k f (0,z) = outcome k f z :=
  NativeClique.applied k f z

theorem shift_save (f : ViewObserver k) (z x : Raw) :
    shifted k f z (save x) = f (save (x+z)) := by
  simp only [shifted,unpack,readView_storeTranscript]

theorem compose (f : ViewObserver k) (z y : Raw) :
    value k (shifted k f z) y = value k f (y+z) := by
  apply congrArg (score realView)
  funext X
  simp only [shifted,unpack,readView_storeTranscript,add_assoc]

theorem range (f : ViewObserver k) (z : Raw) :
    0 ≤ value k f z ∧ value k f z ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

theorem symmetry (f : ViewObserver k) (z : Raw) :
    value k (reflect k f) z = value k f (linear k z) := by
  simp only [value,NativeClique.real_eq,outcome,add_zero,NativeRedact.score_eq]
  refine Fintype.expect_equiv (invert k) _ _ fun s ↦ ?_
  apply congrArg (expectation _)
  funext e
  refine Fintype.expect_equiv (Equiv.subLeft (-coeff k)) _ _ fun A ↦ ?_
  simp only [NativeHints.response,shift_save,reflect_save,transport,point]
  rfl

theorem invariant (f : ViewObserver k) :
    score realView (reflect k f) = score realView f := by
  rw [← value_zero,← value_zero k f,symmetry]
  simp [linear]
  rfl

theorem via_mask (f : ViewObserver k) (E : Mask) :
    |value k f (0,-(fullVec ᵥ* E)) - value k f 0| ≤
      |value k (reflect k (shifted k f (E,0))) (E,0) -
        value k (reflect k (shifted k f (E,0))) 0| +
      |value k f (E,0) - value k f 0| := by
  simp only [symmetry,compose,linear,Prod.mk_add_mk,Prod.fst_zero,Prod.snd_zero,
    vecMul_zero,neg_add_cancel,neg_zero,zero_add,add_zero,sub_zero,zero_sub]
  exact abs_sub_le _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
