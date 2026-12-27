import FormalProof4FHE.LWE.GSWOneCircularDifferenceLawImage

/-! # Binary LWE security for the full response difference -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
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

open DifferencePrice (total)
open NativeDouble (noise)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "W" => width k
local notation "Wires" => HelperEntropy.signals k

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def perWord : Polynomial ℕ :=
  let t := (Polynomial.X+1)^2
  let a := t * (4*t+2)
  a + size*(t*(2*a)+a) + a + a

noncomputable def budget (P : Polynomial ℕ) : Polynomial ℕ :=
  (size+1)*rowPolynomial*(Polynomial.X+1)^2*perWord + P

theorem gates (u : Vec) (v e g : Body) :
    Builds Wires (pull (image k u v e g) Wires) ((N+1)*M*W*perWord.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have h := input (q := modulus k) (n := N) (m := M) (w := W)
  have he : perWord.eval k = adder W + N*(W*(2*adder W)+adder W) + adder W + adder W := by
    simp only [perWord,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  have hc : BatchSize Wires W (image k u v e g) (perWord.eval k) := by
    constructor
    · intro i j
      have hm := plus hq (h.mask i j) (constant (-(shift k u i j)))
      simp only [image,sub_eq_add_neg]
      exact hm.budget (by rw [he]; omega)
    intro j
    have hm := sum hq (fun i (X : Obs) ↦ (-u) i * X.1 i j)
      (fun i ↦ times hq (h.mask i j) ((-u) i)) Finset.univ
    have hh := plus hq (plus hq (plus hq (h.body j) (h.body j)) hm) (constant (adjust k u v e g j))
    simp only [Finset.card_univ,Fintype.card_fin,zero_add,add_zero] at hh
    rw [he]
    exact hh
  exact bundle hc

theorem compiled (P : Polynomial ℕ) (F : Check) (hf : Mixture Wires F (P.eval k)) (u : Vec) :
    Mixture Wires (simulator k F u) ((budget P).eval k) := by
  let coins : ProbComp ((Body) × (Body) × (Body)) := do
    let v ← $ᵗ (Body)
    let g ← tape
    let e ← tape
    return (v,e,g)
  let G := fun p : (Body) × (Body) × (Body) ↦ image k u p.1 p.2.1 p.2.2
  have ht : simulator k F u = fun X ↦ coins >>= fun p ↦ F (G p X) := by
    funext X
    simp only [simulator,coins,G,bind_assoc,LawfulMonad.pure_bind]
  have he : (budget P).eval k = (N+1)*M*W*perWord.eval k + P.eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,size_eq,rowPolynomial_eval]
    rfl
  rw [ht,he]
  exact IntervalCover.Circuit.randomized coins G F (fun p ↦ gates k u p.1 p.2.1 p.2.2) hf

theorem gap (hk : atRoot k ≤ k) (s r : K) (F : Check) :
    |score (freshPair k s r) F - score unif F| ≤ loss k +
      NativeBlock.loss k (noise k) (simulator k F (total k s r)) s := by
  have ht := compare k hk s r F
  rw [abs_sub_comm] at ht
  refine (abs_sub_le _ _ _).trans (add_le_add ht ?_)
  rw [NativeBlock.loss,fair]

/-- Even the choice of the test may depend on the sum of the two secret vectors. -/
theorem secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : (Fin (dimension i) → ZMod (modulus i)) →
        HelperEntropy.Observation i → ProbComp Bool,
        (∀ u, Mixture (HelperEntropy.signals i) (F u) (P.eval i)) →
        (𝔼 s, 𝔼 r, |score (freshPair i s r) (F (total i s r)) -
          score ($ᵗ (HelperEntropy.Observation i)) (F (total i s r))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := DifferencePrice.family hl (budget P)
  refine ⟨_,negligible_ofReal_add loss_small he,?_⟩
  filter_upwards [smaller,h] with i hi ht
  intro F hf
  have hu := ht (fun u ↦ simulator i (F u) u) (fun u ↦ compiled i P (F u) (hf u) u)
  refine (Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦
    gap i hi s r (F (total i s r))).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl hu

theorem direct (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : HelperEntropy.Observation i → ProbComp Bool,
        Mixture (HelperEntropy.signals i) F (P.eval i) →
        (𝔼 s, 𝔼 r, |score (freshPair i s r) F -
          score ($ᵗ (HelperEntropy.Observation i)) F|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := secure hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  exact fun F hf ↦ hi (fun _ ↦ F) (fun _ ↦ hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
