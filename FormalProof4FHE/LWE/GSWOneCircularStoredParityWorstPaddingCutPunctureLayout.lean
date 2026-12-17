import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureFamily

/-! # Choosing any target inside the same deleted set of pairs -/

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


theorem puncture_layout (S : Finset (Fin N)) (o : Fin N) (ho : o ∈ S)
    (hd : S.card = d+1) :
    ∃ (σ : Order d k) (p : Fin (N-d)), σ (.inr p) = o ∧ punctureSet k σ p = S := by
  let U := S.erase o
  have hc : U.card = d := by simp [U,Finset.card_erase_of_mem ho,hd]
  let L : Fin d ≃ ↥U := Fintype.equivOfCardEq (by simp [hc])
  let R : Fin (N-d) ≃ {i : Fin N // i ∉ U} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl]; simp [hc])
  let σ := (Equiv.sumCongr L R).trans (Equiv.sumCompl (· ∈ U))
  let a : {i : Fin N // i ∉ U} := ⟨o,by simp [U]⟩
  let p := R.symm a
  have hp : σ (.inr p) = o := by
    change (R (R.symm a)).val = o
    rw [Equiv.apply_symm_apply]
  refine ⟨σ,p,hp,?_⟩
  have hu : inside k σ = U := by
    ext i
    rw [inside,Finset.mem_image]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (L j).property
    intro hi'
    refine ⟨L.symm ⟨i,hi'⟩,Finset.mem_univ _,?_⟩
    change (L (L.symm ⟨i,hi'⟩)).val = i
    rw [Equiv.apply_symm_apply]
  rw [punctureSet,hp,hu]
  exact Finset.insert_erase ho

def omitInternal (S : Finset (Fin N)) (A : Coefficients k) (s : Secret k) (e : NoiseT) :=
  labelledRows k A s e (fun j ↦ if j.val.1 ∈ S ∧ j.val.2 ∈ S then 0 else productBit k s j)

noncomputable def selfAgreement (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (o : Fin N) (f : System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag
    (f (omitInternal k S A s e) o = f (equations k A s e) o))

theorem self_bit (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (p : Fin (N-d))
    (f : System k → Secret k) :
    selfAgreement k hk r (punctureSet k σ p) (σ (.inr p)) f =
      bitAgreement k hk r σ p f (fun _ X ↦ f X (σ (.inr p))) := rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
