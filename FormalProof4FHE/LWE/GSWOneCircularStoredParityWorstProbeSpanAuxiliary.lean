import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanModel

/-! # Adding auxiliary decoder outputs to the quadratic probes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

abbrev points (r : ℕ) := ↥(probes r 2)
def length (r s : ℕ) := s + (probes r 2).card

noncomputable def orderCols (r s : ℕ) : Fin (length r s) ≃ Fin s ⊕ points r :=
  Fintype.equivOfCardEq (by unfold points length; rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe])

variable {s : ℕ} (g : Fin s → Guess k)

noncomputable def columns (A : Fin s → Secret k) (F : H → Secret k) :=
  (Sum.elim A (fun z : points r ↦ F z.val)) ∘ orderCols r s

theorem columns_hit (A : Fin s → Secret k) (F : H → Secret k) (hg : generated F A)
    (z : H) : member (columns k A F) (F z) = true := by
  by_contra! hn
  obtain ⟨u,hu,hc⟩ := separator _ _ (Bool.eq_false_iff.mpr hn)
  have he (i : Fin s ⊕ points r) :
      form u (Sum.elim A (fun w : points r ↦ F w.val) i) = false := by
    simpa [columns] using hc ((orderCols r s).symm i)
  exact Bool.noConfusion (hu.symm.trans (form_blank F A hg u
    (fun i ↦ he (.inl i)) (fun w hw ↦ he (.inr ⟨w,hw⟩)) z))

noncomputable def auxTest : Obs := fun b v ↦
  member (columns k (fun i ↦ response k e p (g i) v b (origin r)) (response k e p f v b))
    (known k e b)

theorem aux_build (P : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (hg : ∀ i j, Builds S {fun v ↦ g i v j} (P.eval k))
    (hm : length r s ≤ N) (b : L) :
    Builds S {auxTest k e p f g b} ((testPoly (Gates.budget P 1)).eval k) := by
  apply member_build k (fun v ↦ columns k (fun i ↦ response k e p (g i) v b (origin r))
    (response k e p f v b)) (known k e b) (Gates.budget P 1) (by rwa [Fintype.card_fin])
  intro i j
  obtain ⟨a,rfl⟩ := (orderCols r s).symm.surjective i
  simp only [columns,Function.comp_apply,Equiv.apply_symm_apply]
  cases a with
  | inl l => exact response_build k e p (g l) P (hg l) b _ j
  | inr z => exact response_build k e p f P hf b _ j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
