import FormalProof4FHE.LWE.GSWOneCircularNativeSpanFlips
import FormalProof4FHE.LWE.GSWOneCircularComplementSingleFamily

/-! # Gate cost of complementing any fixed set of stored GSW controls -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Tangent.Clique.Direct
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw)
open Tangent.Clique.Direct.Complement.Single (gradient value)
open Interaction (Groups)
open Extrapolate (score delta)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "GroupN" => Finset (Fin (dimension k))

local notation "R" => ZMod (modulus k)

def raw (T : GroupN) (X : O) := flipRaw g pub T (loadView X)

theorem reflect_size (c : Option (Fin N × R)) (z : R) (f : O → R)
    (hf : Has S W f 0) :
    Has S W (fun x ↦ Flip.reflect c (f x) + z) (scaleCost W + adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hh : Has S W (fun x ↦ Flip.reflect c (f x)) (scaleCost W) := by
    unfold Flip.reflect
    by_cases hc : c.isSome = true
    · simp only [hc,ite_true]
      simpa only [zero_add] using negate hq hf
    simp only [hc]
    exact hf.budget (Nat.zero_le _)
  simpa only [add_zero] using plus hq hh (constant z)

theorem raw_size (T : GroupN) : BatchSize S W (raw k T) (scaleCost W + adder W) := by
  let E := Complement.flag g pub T
  let Z := stamp g pub (Complement.indicator T)
  have h := NativeHints.load_size k
  constructor
  · intro i j
    exact reflect_size k (E j) (Z.1 i j) _ (h.mask i j)
  intro j
  exact reflect_size k (E j) (Z.2 j) _ (h.body j)

noncomputable def cost (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (size+1)*rowPolynomial*w*(w*(2*a)+a) + P

theorem cost_eval (P : Polynomial ℕ) : (cost P).eval k =
    (N+1)*M*W*(scaleCost W + adder W) + P.eval k := by
  simp only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem public_gates (P : Polynomial ℕ) (d : offer) (hd : Mixture S d (P.eval k))
    (T : GroupN) : Mixture S (applyTo g pub d T) ((cost P).eval k) := by
  let G := publicMap g pub T
  have he : pull G S = pull (raw k T) (signals k) := by
    unfold StoredParity.Circuit.wires stored pull G signals
    rw [Set.image_image]
    simp only [Function.comp_def,publicMap,readView_storeTranscript]
    rfl
  have hg : Builds S (pull G S) ((N+1)*M*W*(scaleCost W + adder W)) := by
    rw [he]
    exact bundle (raw_size k T)
  rw [cost_eval]
  obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun x ↦ ha (G x)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

theorem flip_bijective (T : GroupN) : Function.Bijective (flipRaw g pub T) := by
  have he (a : Option (Fin N × R)) (x : R) : Flip.reflect a (Flip.reflect a x) = x := by
    unfold Flip.reflect
    cases a <;> simp
  have hh : Function.Involutive (Complement.negateRows g pub T) := by
    intro X
    exact Prod.ext (funext fun _ ↦ funext fun _ ↦ he _ _) (funext fun _ ↦ he _ _)
  exact (Equiv.addRight (stamp g pub (Complement.indicator T))).bijective.comp hh.bijective

theorem ideal_apply (d : offer) (T : GroupN) :
    score uniformView (applyTo g pub d T) = score uniformView d := by
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,applyTo,publicMap,readView_storeTranscript,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  rw [← Fintype.expect_eq_sum_div_card,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.ofBijective _ (flip_bijective k T)) _ _ fun _ ↦ rfl

end FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
