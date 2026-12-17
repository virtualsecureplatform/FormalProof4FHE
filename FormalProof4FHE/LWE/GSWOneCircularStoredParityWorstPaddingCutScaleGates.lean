import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleUniform

/-! # Gate cost of rescaling the equation system -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)

noncomputable def dilationCost : Polynomial ℕ :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  size*size*(size+1)*(l*(2*(l*(4*l+2)))+l*(4*l+2))

private theorem collectScaled {a : ℕ} (U : Edge k → Signals (System k))
    (h : ∀ j, Builds (systemWires k) (U j) a) :
    Builds (systemWires k) (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))

theorem rescale_gates (hk : 1 ≤ k) (t : ℕ) (C : Coefficients k) :
    Builds (systemWires k) (pull (rescaleRows k t C) (systemWires k)) (dilationCost.eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hm (j : Edge k) (i : Fin N) :
      Has (systemWires k) ww (fun X ↦ (rescaleRows k t C X j).1 i)
        (scaleCost ww + adder ww) := by
    simpa only [zero_add,add_zero,rescaleRows,scaleCost] using!
      plus hq (times hq (system_mask k j i) (t:T)) (constant (lowOffset k t C j i))
  have hb (j : Edge k) :
      Has (systemWires k) ww (fun X ↦ (rescaleRows k t C X j).2)
        (scaleCost ww + adder ww) := by
    exact (times hq (system_body k j) (t:T)).budget
      (by rw [zero_add]; exact Nat.le_add_right _ _)
  let a := scaleCost ww + adder ww
  have hg := (collectScaled k _ (fun j ↦ gather _ (hm j))).parallel (collectScaled k _ hb)
  refine Builds.budget ?_ (show E₀ * (N * a) + E₀ * a ≤ _ from ?_)
  · simpa only [systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,pull,Set.image_union,Set.image_iUnion,← Set.range_comp,
      Function.comp_def] using! hg
  have hl : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [a,scaleCost,dilationCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,Disclosure.Selective.Counts.high_width k hk]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  exact le_of_eq (by unfold scale; ring)



theorem rescale_decoder (hk : 1 ≤ k) (t u b r : ℕ) (ht : 0 < t) (hu : t*u = D)
    (hr : t*(b+N) ≤ r) (J : Polynomial ℕ) (ε : ℝ)
    (h : simultaneousEquations k (J.eval k) r ε) :
    ∃ g : System k → Secret k,
      (∀ o, Builds (systemWires k) {fun X ↦ g X o} ((dilationCost+J).eval k)) ∧
      weightRisk k g u b ≤ ε := by
  obtain ⟨f,hf,hb,_⟩ := h
  obtain ⟨C,hc⟩ := rescale_risk k hk t u b r ht hu hr f
  refine ⟨f ∘ rescaleRows k t C,fun o ↦ ?_,hc.trans hb⟩
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (rescale_gates k hk t C).series ((hf o).subst (rescaleRows k t C))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
