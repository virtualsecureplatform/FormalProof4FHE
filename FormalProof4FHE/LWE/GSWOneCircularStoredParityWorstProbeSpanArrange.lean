import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanBlocks

/-! # A clean block gives quadratic exposed coordinates -/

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

open Restriction Extrapolate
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
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

theorem arrange (A : Finset (Fin N)) (h : A.card = r) :
    ∃ a : Order r k, (∀ i, a (.inl i) ∈ A) ∧ (∀ j, a (.inr j) ∉ A) := by
  let u : Fin r ≃ ↥A := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,h])
  let v : Fin (N-r) ≃ ↥(Aᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,h])
  let t : ↥(Aᶜ) ≃ {j // j ∉ A} := Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl)
  let a := (Equiv.sumCongr u (v.trans t)).trans (Equiv.sumCompl (· ∈ A))
  exact ⟨a,fun i ↦ (u i).property,fun j ↦ (t (v j)).property⟩

theorem quadratic_on (A : Finset (Fin N)) (hi : ∀ i, e (.inl i) ∈ A)
    (ho : ∀ j, e (.inr j) ∉ A) (x : Sample k) (h : clean (Basin.update k p f x) A) :
    simple k e p f 2 x := by
  intro j
  obtain ⟨z,rfl⟩ := e.surjective j
  cases z with
  | inl i =>
    simp only [row,known,join,Equiv.coe_fn_mk,e.symm_apply_apply,Sum.elim_inl]
    exact Degree.constant _ _
  | inr j =>
    have hu (y : Secret k) : known k e (disclose k e y) (e (.inr j)) = y (e (.inr j)) := by
      simp [known,disclose,join]
    simp only [row,hu]
    exact restrict_low _ e A h hi _ (ho j) _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
