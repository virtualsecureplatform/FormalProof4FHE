import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutHintFamily

/-! # Checking candidate secrets independently of every cut label -/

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



open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "mag" => LatticeCrypto.centeredRepr

theorem project_word {F : System k → T} (h : Has (systemWires k) ww F n) :
    Has (systemWires k) w (lower k ∘ F) n := by
  refine h.series (n := 0) (.wires ?_)
  rintro _ ⟨d,rfl⟩
  have hd : d.val < ww := by omega
  refine ⟨⟨d.val,hd⟩,?_⟩
  funext X
  have he : lower k (F X) = (↑(F X).val : Z) :=
    (congrArg (lower k) (ZMod.natCast_zmod_val _)).symm.trans (map_natCast _ _)
  simp only [Function.comp_apply,word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,
    decide_eq_true hd,Bool.true_and,he,ZMod.val_natCast,show D = 2^w by rfl,
    Nat.testBit_mod_two_pow]


noncomputable def checkFold (g : System k → Secret k) (b : ℕ) (X : System k) :=
  decide (∀ j, closeRow k b (g X) j (X j))

noncomputable def foldCost (J : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  let u := l*(4*l+2)
  let c := size*(l*(J+0+1)+u) + l*(J+J+1+0+1) + u + l*(2*u) + u
  let v := c+c+u+d
  size*size*(v+v+1+1)


theorem fold_gates (hk : 1 ≤ k) (g : System k → Secret k) (J : Polynomial ℕ)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} (J.eval k)) (b : ℕ) :
    Builds (systemWires k) {checkFold k g b} ((foldCost J).eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have h := every (fun j X ↦ (mag (rowResidue k (g X) j (X j))).natAbs ≤ 2*b)
    (fun j ↦ interval (show D = 2^w by rfl) (project_word k
      (plus hq (residual_gates k g _ hg j) (residual_gates k g _ hg j))) (2*b))
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have ht : checkFold k g b = fun X ↦ decide (∀ j,
      (mag (rowResidue k (g X) j (X j))).natAbs ≤ 2*b) := by
    funext X
    apply Bool.eq_iff_iff.mpr
    unfold checkFold
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact Iff.rfl
  rw [ht]
  apply h.budget
  simp only [foldCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,residueCost,scaleCost,
    adder,Disclosure.Selective.Counts.high_width k hk]
  exact Nat.mul_le_mul_right _ he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
