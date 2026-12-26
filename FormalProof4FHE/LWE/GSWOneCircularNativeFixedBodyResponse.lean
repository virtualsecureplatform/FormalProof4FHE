import FormalProof4FHE.LWE.GSWOneCircularNativeRedactSecurity

/-! # Fixing the response vector by adjusting one mask row -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFixedBody
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (translate_body observeBody response)
open NativeDense (encode label_eq)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack)

/-! ## Fixing a body vector by changing one mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "unpackView" => unpack (native k) (publicSamples k) (n := N)

def patch (p : Fin N) (v : Body) : Mask := Matrix.of fun i j ↦ (Pi.single p (v j) : Fin N → R) i

def setBody (p : Fin N) (b x : Body) (Y : Obs) : Obs :=
  (Y.1 + patch k p (b-Y.2),x)

def test (p : Fin N) (b x : Body) (f : ViewObserver k) : ViewObserver k :=
  fun X ↦ f (save (setBody k p b x (unpackView X)))

theorem test_save (p : Fin N) (b x : Body) (f : ViewObserver k) (A : Mask) (y : Body) :
    test k p b x f (save (A,y)) = f (save (A + patch k p (b-y),x)) := by
  simp only [test,setBody,unpack,readView_storeTranscript]

theorem inserted (p : Fin N) (s : Ks) (hp : s p = true) (v : Body) :
    binaryEmbed s ᵥ* patch k p v = v := by
  funext j
  change binaryEmbed s ⬝ᵥ Pi.single p (v j) = _
  rw [dotProduct_single]
  simp [binaryEmbed,hp]

noncomputable def uniform (f : ViewObserver k) (x : Body) :=
  𝔼 A, response k f A x

noncomputable def fixed (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x : Body) :=
  observeBody k (test k p b x f) s v

theorem ideal_eq (p : Fin N) (b x : Body) (f : ViewObserver k) :
    score idealView (test k p b x f) = uniform k f x := by
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,expectation_pure]
  rw [NativePad.avg_prod,Finset.expect_comm]
  have he (y : Body) :
      (𝔼 A : Mask, Pr[= true | test k p b x f (save (A,y))].toReal) = uniform k f x := by
    refine Fintype.expect_equiv (Equiv.addRight (patch k p (b-y))) _ _ fun A ↦ ?_
    rw [test_save]
    rfl
  simp only [he,Finset.expect_const Finset.univ_nonempty]

end

/-! ## A uniform target body and a conditioned mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

theorem relocate (p : Fin N) (s : Ks) (hp : s p = true) (v : Body)
    (F : Mask → Body → ℝ) :
    (𝔼 A, F A (binaryEmbed s ᵥ* A + v)) =
      𝔼 b, 𝔼 A, F (A + patch k p (b-(binaryEmbed s ᵥ* A + v))) b := by
  let y := fun A : Mask ↦ binaryEmbed s ᵥ* A + v
  have ht (t : Body) :
      (𝔼 A, F A (y A)) = 𝔼 A, F (A + patch k p t) (y A + t) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (patch k p t)) _ _ fun A ↦ ?_
    simp only [Equiv.coe_addRight,y,vecMul_add,inserted k p s hp,add_right_comm _ t v]
  calc
    _ = 𝔼 t, 𝔼 A, F (A + patch k p t) (y A + t) := by
      simp only [← ht,Finset.expect_const Finset.univ_nonempty]
      rfl
    _ = _ := by
      rw [Finset.expect_comm,Finset.expect_comm (f := fun b A ↦
        F (A + patch k p (b - (binaryEmbed s ᵥ* A + v))) b)]
      refine Finset.expect_congr rfl fun A _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.addLeft (y A)) _ _ fun t ↦ ?_
      rw [Equiv.coe_addLeft]
      change _ = F (A + patch k p (y A + t - y A)) _
      rw [add_sub_cancel_left]

theorem fixed_eq (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x : Body) :
    fixed k p f s v b x =
      expectation Noise (fun e ↦ 𝔼 A, response k f
        (A + patch k p (b-(binaryEmbed s ᵥ* A + v + e))) x) := by
  rw [fixed,NativeRedact.score_eq]
  simp only [response,test_save]

theorem conditioned (p : Fin N) (s : Ks) (hp : s p = true) (v z : Body)
    (f : ViewObserver k) :
    observeBody k f s (v + z) = 𝔼 b, fixed k p f s v b (b+z) := by
  rw [NativeRedact.score_eq]
  simp only [fixed_eq]
  rw [← HelperEntropy.exchange]
  apply congrArg (expectation Noise)
  funext e
  have h := relocate k p s hp (v+e) (fun A b ↦ response k f A (b+z))
  simpa only [← add_assoc,add_right_comm _ z e] using h

theorem uniform_move (f : ViewObserver k) (z : Body) :
    (𝔼 b, uniform k f (b+z)) = 𝔼 b, uniform k f b :=
  Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

end

/-! ## Circuit size for fixing the response words -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "W" => width k
local notation "unpackView" => unpack (native k) (publicSamples k) (n := N)

def word (i : ℕ) := width i * (2*adder (width i)) + adder (width i) + adder (width i)

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (size+1)*rowPolynomial*w*(w*(2*a)+a+a) + P

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = (N+1)*M*W*word k + P.eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem built (p : Fin N) (b x : Body) :
    BatchSize S W (fun Y : O ↦ setBody k p b x (unpackView Y)) (word k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := NativeHints.load_size k
  constructor
  · intro i j
    by_cases hi : i = p
    · subst i
      have h := plus hq (hu.mask p j)
        (plus hq (constant (b j)) (times hq (hu.body j) (-1)))
      simpa only [setBody,Matrix.add_apply,patch,Matrix.of_apply,Pi.single_eq_same,
        Pi.sub_apply,neg_one_mul,sub_eq_add_neg,zero_add,word] using h
    simp only [setBody,Matrix.add_apply,patch,Matrix.of_apply,Pi.single_eq_of_ne hi,add_zero]
    exact (hu.mask i j).budget (Nat.zero_le _)
  · intro j
    exact (constant (x j)).budget (Nat.zero_le _)

theorem gates (P : Polynomial ℕ) (f : ViewObserver k) (hf : Mixture S f (P.eval k))
    (p : Fin N) (b x : Body) : Mixture S (test k p b x f) ((budget P).eval k) := by
  let X := fun Y : O ↦ setBody k p b x (unpackView Y)
  let G := fun Y ↦ save (X Y)
  have he : pull G S = pull X (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds S (pull G S) ((N+1)*M*W*word k) := by
    rw [he]
    exact bundle (built k p b x)
  rw [budget_eval]
  obtain ⟨I,inst,μ,u,hp,h1,hu,ha⟩ := hf
  refine ⟨I,inst,μ,fun i ↦ u i ∘ G,hp,h1,?_,fun Y ↦ ha (G Y)⟩
  intro i
  have hr := (hu i).subst G
  rw [show pull G {u i} = {u i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeFixedBody
