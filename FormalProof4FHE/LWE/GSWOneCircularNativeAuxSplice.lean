import FormalProof4FHE.LWE.GSWOneCircularNativeAuxMain
import FormalProof4FHE.LWE.GSWOneCircularStoredParitySplice

/-! # Selecting disjoint columns from two independent samples -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAux
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "O" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
open Affine.Digits

def mix (h : Fin M → Bool) (v w : Y) : Y := fun i ↦ if h i then v i else w i

def mixedMask (h : Fin M → Bool) (A B : Mask) : Mask :=
  Matrix.of (fun i j ↦ if h j then A i j else B i j)

theorem mask_select (h : Fin M → Bool) (F : Mask → ℝ) :
    (𝔼 A, 𝔼 B, F (mixedMask k h B A)) = 𝔼 A, F A := by
  let τ := fun z : Mask × Mask ↦ (mixedMask k h z.2 z.1, mixedMask k h z.1 z.2)
  have hi : Function.Involutive τ := by
    intro z
    apply Prod.ext <;> ext i j <;> cases e : h j <;> simp [τ,mixedMask,e]
  have he := Fintype.expect_equiv (Equiv.ofBijective τ hi.bijective)
    (fun z ↦ F (τ z).1) (fun z ↦ F z.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa using he

theorem noise_select (h : Fin M → Bool) (F : Y → ℝ) :
    expectation Noise (fun e ↦ expectation Noise (fun f ↦ F (mix k h f e))) =
      expectation Noise F := by
  let τ := fun z : Y × Y ↦ (mix k h z.2 z.1, mix k h z.1 z.2)
  have hi : Function.Involutive τ := by
    intro z
    apply Prod.ext <;> funext j <;> cases b : h j <;> simp [τ,mix,b]
  have hp (e f : Y) : probOutput Noise e * probOutput Noise f =
      probOutput Noise (mix k h f e) * probOutput Noise (mix k h e f) := by
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases b : h i <;> simp [mix,b,mul_comm]
  conv_rhs =>
    arg 2
    change fun e ↦ F e
    ext e
    rw [← expectation_const Noise (F e)]
  unfold expectation
  simp_rw [Finset.mul_sum,← mul_assoc,← ENNReal.toReal_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.ofBijective _ hi.bijective) _ _ fun z ↦ ?_
  exact congrArg (fun a : ℝ≥0∞ ↦ a.toReal * F (mix k h z.2 z.1)) (hp z.1 z.2)

theorem select_shift (h : Fin M → Bool) (s : Ks) (A B : Mask) (e f v w : Y) :
    Splice.select k h (B,binaryEmbed s ᵥ* B + f + w) (A,binaryEmbed s ᵥ* A + e + v) =
      (mixedMask k h B A,binaryEmbed s ᵥ* mixedMask k h B A + mix k h f e + mix k h w v) := by
  apply Prod.ext
  · rfl
  funext j
  cases b : h j <;> simp [Splice.select,mixedMask,mix,b,vecMul,dotProduct]

/-! ## Distribution and circuit size of observations made in two stages -/

def combine (h : Fin M → Bool) (y x : O) : O :=
  save (Splice.select k h (unpack g pub x) (unpack g pub y))

def combined (h : Fin M → Bool) (d : ViewObserver k) : Observer k :=
  fun y x ↦ d (combine k h y x)

theorem combine_flip (h : Fin M → Bool) (y x : O) :
    combine k h y x = combine k (fun j ↦ !(h j)) x y := by
  unfold combine
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · ext i j
    cases b : h j <;> simp [Splice.select,b]
  funext j
  cases b : h j <;> simp [Splice.select,b]

theorem combined_small (h : Fin M → Bool) (d : ViewObserver k) {a : ℕ}
    (hd : Mixture S d a) : SmallBoth k (combined k h d) a := by
  constructor
  · intro y
    obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
    refine ⟨I,inst,μ,fun i ↦ f i ∘ combine k h y,hp,h1,?_,fun x ↦ ha _⟩
    intro i
    have hr := (hf i).subst (combine k h y)
    rw [show pull (combine k h y) {f i} = {f i ∘ combine k h y} from Set.image_singleton] at hr
    simpa only [zero_add] using Builds.series (Splice.wire k h y) hr
  intro s t
  have hw (x : O) : Builds S (pull (fun y ↦ combine k h y x) S) 0 := by
    simp_rw [combine_flip k h]
    exact Splice.wire k _ _
  simpa only [zero_add] using! IntervalCover.Circuit.randomized
    (NativeHints.translated k s (stamp g pub t)) (fun x y ↦ combine k h y x) d hw hd

theorem pair_law (h : Fin M → Bool) (d : ViewObserver k) (s : Ks) (v w : Y) :
    observeBody k (fun y ↦ NativeHints.translated k s (0,w) >>= combined k h d y) s v =
      observeBody k d s (mix k h w v) := by
  simp only [observeBody,Extrapolate.score,NativeHints.translated,Tangent.Twin.fixed,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,
    Prod.mk_add_mk,add_zero,combined,combine,unpack,readView_storeTranscript,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,select_shift]
  let F := fun (A : Mask) (e : Y) ↦
    Pr[= true | d (save (A,binaryEmbed s ᵥ* A + e + mix k h w v))].toReal
  refine Eq.trans ?_ (mask_select k h (fun A ↦ expectation Noise (F A)))
  apply Finset.expect_congr rfl
  intro A _
  rw [HelperEntropy.exchange]
  apply Finset.expect_congr rfl
  intro B _
  exact noise_select k h (F (mixedMask k h B A))

end FormalProof4FHE.LWE.GSWOneCircular.NativeAux
