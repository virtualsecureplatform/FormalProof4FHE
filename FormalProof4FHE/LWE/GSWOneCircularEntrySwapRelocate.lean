import FormalProof4FHE.LWE.GSWOneCircularEntrySwapPin

/-! # Changing fixed coordinates of a secret in a fresh GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open NativeBias (uniform_average)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run rowMask)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeHints (observeBody)
open NativeMirror (MapPos MapCol top single shift_save)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeXor (Fits)
open GSWBinaryRandomization (Monomial monomialValue)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Changing fixed secret coordinates through affine corrections -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)

local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "base" => (fun s : Bits (dimension k) ↦
  (binaryEmbed s : Fin (dimension k) → ZMod (modulus k)))

theorem term (u : Vec) (m : Monomial N) (a : R) :
    Fits (fun _ : Ks ↦ True) (fun t ↦
      a * monomialValue m (base t) - a * monomialValue m (base t - u)) := by
  cases m with
  | zero =>
    apply Fits.congr (NativeXor.constant (0:R))
    intro s _
    simp [monomialValue]
  | linear i =>
    apply Fits.congr (NativeXor.constant (a*u i))
    intro s _
    simp [monomialValue]
    ring
  | quadratic i j =>
    apply Fits.congr (((((NativeXor.bit j).mul (u i)).add
      ((NativeXor.bit i).mul (u j))).sub (NativeXor.constant (u i*u j))).mul a)
    intro s _
    simp only [monomialValue,Pi.sub_apply,NativeXor.val,binaryEmbed]
    ring

theorem affine (u : Vec) :
    ∃ (L : Mask) (v : Body), ∀ s t : Ks, base t = base s + u →
      Q t - Q s = base t ᵥ* L + v := by
  choose a b ha using fun c ↦ term k u (gshape c) (gwt c)
  refine ⟨Matrix.of (fun i c ↦ a c i),b,?_⟩
  intro s t he
  funext c
  have ht := ha c t trivial
  dsimp only at ht he
  rw [sub_eq_of_eq_add he] at ht
  exact ht

noncomputable def coeff (u : Vec) : Mask := (affine k u).choose
noncomputable def intercept (u : Vec) : Body := (affine k u).choose_spec.choose

noncomputable def relocate (u : Vec) (X : Obs) : Obs :=
  (X.1 - coeff k u,X.2 + u ᵥ* X.1 + intercept k u)

theorem point (u : Vec) (s t : Ks) (he : base t = base s + u) (A : Mask) (v e : Body) :
    relocate k u (A,base s ᵥ* A + (Q s + v) + e) =
      (A - coeff k u,base t ᵥ* (A - coeff k u) + (Q t + v) + e) := by
  have h : Q t = base t ᵥ* coeff k u + intercept k u + Q s :=
    eq_add_of_sub_eq ((affine k u).choose_spec.choose_spec s t he)
  simp only [relocate,h,he,vecMul_sub,add_vecMul]
  congr 1
  abel

theorem adjusted (u : Vec) (s t : Ks) (he : base t = base s + u) (D : offer) (v : Body) :
    observeBody k (applyMap k (relocate k u) D) s (Q s + v) =
      observeBody k D t (Q t + v) := by
  simp only [NativeRedact.score_eq,NativeHints.response,apply_save,point k u s t he]
  apply congrArg (expectation Noise)
  funext e
  exact Fintype.expect_equiv (Equiv.subRight (coeff k u)) _ _ fun _ ↦ rfl

theorem delta_adjusted (u : Vec) (s t : Ks) (he : base t = base s + u) (D : offer) (c : Col) :
    delta k s c (applyMap k (relocate k u) D) = delta k t c D := by
  have h := adjusted k u s t he D 0
  rw [add_zero,add_zero] at h
  rw [delta,delta,h,sub_eq_add_neg (Q s),adjusted k u s t he,sub_eq_add_neg (Q t)]

end

/-! ## Circuit bounds for fixed changes of the secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)

local notation "Vec" => Fin (dimension k) → ZMod (modulus k)

def word (i : ℕ) :=
  dimension i * (scaleCost (width i) + adder (width i)) + adder (width i) + adder (width i)

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (size+1)*rowPolynomial*w*(size*(w*(2*a)+a)+a+a) + P

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = (N+1)*M*W*word k + P.eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem built (u : Vec) : BatchSize S W (fun Y : O ↦ relocate k u (readRaw Y)) (word k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := NativeHints.load_size k
  constructor
  · intro i j
    have h := plus hq (hu.mask i j) (constant (-coeff k u i j))
    simp only [relocate,sub_eq_add_neg]
    exact h.budget (by unfold word; omega)
  intro j
  have hs := sum hq (fun i Y ↦ u i * (readRaw Y).1 i j)
    (fun i ↦ times hq (hu.mask i j) (u i)) Finset.univ
  have h := plus hq (plus hq (hu.body j) hs) (constant (intercept k u j))
  simpa only [relocate,Pi.add_apply,vecMul,dotProduct,Finset.card_univ,Fintype.card_fin,
    zero_add,add_zero,word,scaleCost] using h

theorem gates (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) (u : Vec) :
    Mixture S (applyMap k (relocate k u) D) ((budget P).eval k) := by
  let X := fun Y : O ↦ relocate k u (readRaw Y)
  let G := fun Y ↦ save (X Y)
  have he : pull G S = pull X (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds S (pull G S) ((N+1)*M*W*word k) := by
    rw [he]
    exact bundle (built k u)
  rw [budget_eval]
  obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun Y ↦ ha (G Y)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

end

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
