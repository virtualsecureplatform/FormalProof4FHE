import FormalProof4FHE.LWE.GSWOneCircularDifferenceLawGates
import FormalProof4FHE.LWE.GSWOneCircularOrdinaryEnergySecurity

/-! # Two conditional evaluations of one stored-key observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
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

open DifferenceLaw (response freshPair)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

/-! ## Independent executions on a common input -/

section

variable {X : Type} {S : Signals X} {a b : ℕ}

def joint (F G : X → ProbComp Bool) (x : X) := Tangent.gate G (F x) x

theorem joint_rate (F G : X → ProbComp Bool) (x : X) :
    Pr[= true | joint F G x].toReal =
      Pr[= true | F x].toReal * Pr[= true | G x].toReal := by
  simpa only [joint,score,LawfulMonad.pure_bind] using Tangent.gate_score (pure x) G (F x)

theorem joint_build {F G : X → ProbComp Bool} (hf : Mixture S F a) (hg : Mixture S G b) :
    Mixture S (joint F G) (a+b+1) := by
  obtain ⟨I,hI,p,f,hp,hs,hf,he⟩ := hf
  obtain ⟨J,hJ,q,g,hq,ht,hg,hu⟩ := hg
  refine ⟨I × J,inferInstance,fun t ↦ p t.1 * q t.2,fun t x ↦ f t.1 x && g t.2 x,
    fun t ↦ mul_nonneg (hp _) (hq _),?_,fun t ↦ combine (hf t.1) (hg t.2) (· && ·),?_⟩
  · rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,hs,ht,one_mul]
  intro x
  change Pr[= true | joint F G x].toReal = _
  rw [joint_rate]
  change Sketch.accept (F x) * Sketch.accept (G x) = _
  rw [he x,hu x,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [and_eq]
  ring

end

/-! ## The two executions used for response autocorrelation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "W" => width k
local notation "Wires" => HelperEntropy.signals k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

def clear (X : Obs) : Obs := (X.1,0)

theorem clear_gates (F : Check) {a : ℕ} (hf : Mixture Wires F a) :
    Mixture Wires (fun X ↦ F (clear k X)) a := by
  have hx : BatchSize Wires W (clear k) 0 := by
    constructor
    · intro i j
      exact input.mask i j
    intro j
    exact constant 0
  have hh := bundle hx
  rw [mul_zero] at hh
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hf
  refine ⟨I,hI,p,fun i ↦ f i ∘ clear k,hp,ht,fun i ↦ ?_,fun x ↦ he _⟩
  have hu := hh.series ((hf i).subst (clear k))
  simpa only [pull,Set.image_singleton,zero_add] using hu

def test (d : offer) (w : Body) : Check :=
  let F := NativeResize.query k d (0,w)
  joint F (fun X ↦ F (clear k X))

noncomputable def rate (d : offer) (A : Mask) (y : Body) :=
  Pr[= true | d (save (A,y))].toReal

theorem test_rate (d : offer) (w : Body) (X : Obs) :
    Pr[= true | test k d w X].toReal = rate k d X.1 (X.2+w) * rate k d X.1 w := by
  rw [test,joint_rate]
  rcases X with ⟨A,y⟩
  simp only [clear,NativeResize.query,rate,Prod.mk_add_mk,add_zero,zero_add]

noncomputable def budget (P : Polynomial ℕ) := queryPoly P + queryPoly P + 1

theorem compiled (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k)) (w : Body) :
    Mixture Wires (test k d w) ((budget P).eval k) := by
  have h := NativeResize.query_gate k d P hd (0,w)
  rw [budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact joint_build h (clear_gates k _ h)

def signal (s : K) (A : Mask) (e : Body) : Body := binaryEmbed s ᵥ* A + Q s + e

theorem paired (s r : K) (A : Mask) (e g : Body) :
    response k s r A + e - g = signal k s A e - signal k r A g := by
  unfold response signal
  abel

theorem real_rate (d : offer) (s r : K) (w : Body) :
    score (freshPair k s r) (test k d w) = 𝔼 A, expectation tape fun g ↦ expectation tape fun e ↦
      rate k d A (signal k s A e - signal k r A g + w) * rate k d A w := by
  simp only [score,freshPair,PartialSearch.event,bind_assoc,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,test_rate,paired]

theorem uniform_rate (d : offer) (w : Body) :
    score unif (test k d w) = 𝔼 A, 𝔼 y, rate k d A (y+w) * rate k d A w := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,test_rate]
  rw [← Finset.univ_product_univ,Finset.expect_product]

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
