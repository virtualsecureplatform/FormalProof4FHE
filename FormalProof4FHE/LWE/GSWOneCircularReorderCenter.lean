import FormalProof4FHE.LWE.GSWOneCircularReorderSelected

/-! # Removing a quadratic remainder from the genuine self-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Body" => Fin M → ZMod q

def tangentAt (y : Fin n → ZMod q) : Half :=
  (-((masks e).symm (Restriction.derivative g p y)).1, -Layout.cross g n p y)

theorem evaluate (s : Bits d) (y : Fin n → ZMod q) :
    phase g p (tangentAt g p e y) s =
      Restriction.internal e g p s - Layout.cross g n p (Restriction.hidden e s - y) := by
  let C := (masks e).symm (Restriction.derivative g p y)
  have h := joined e s (fun _ ↦ false) C.1 C.2
  rw [Prod.mk.eta,show masks e C = _ from (masks e).apply_symm_apply _, Restriction.split] at h
  have hz : (binaryEmbed (fun _ : Fin (n-d) ↦ false) : Fin (n-d) → ZMod q) = 0 := by
    funext i
    simp [binaryEmbed]
  have hk : (known e (fun _ ↦ false) : Fin n → ZMod q) = 0 := by
    unfold known
    rw [hz]
    funext i
    change Sum.elim _ _ (e.symm i) = _
    cases e.symm i <;> rfl
  rw [hk,add_zero,hz,zero_vecMul,add_zero] at h
  have hp := Restriction.polar g p (Restriction.hidden e s - y) y
  rw [sub_add_cancel,h] at hp
  unfold Restriction.internal
  rw [hp]
  change -Layout.cross g n p y - vecMul (binaryEmbed s) (-C.1) = _
  rw [vecMul_neg]
  abel

def trimmed (Y : Bits d → Fin n → ZMod q) (s : Bits d) :=
  Restriction.internal e g p s - Layout.cross g n p (Restriction.hidden e s - Y s)

variable (χ : ProbComp (ZMod q))

noncomputable def changeAt (Y : Bits d → Fin n → ZMod q) :=
  |accept g p D e χ (Restriction.internal e g p) - accept g p D e χ (trimmed g p e Y)|

theorem compare (Y : Bits d → Fin n → ZMod q) :
    |advantage g n p χ D - changeAt g p D e χ Y| ≤
      |gapAt g p D e χ (fun s ↦ phase g p (tangentAt g p e (Y s)) s)| := by
  rw [genuine g p D e χ]
  simp only [evaluate]
  unfold changeAt gapAt
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact le_rfl

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform_remainder {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k)
        (Y : Fin (N.eval k) → Fin (dimension k) → ZMod (modulus k))
        (pick : Bits (r k) → Fin (N.eval k)),
        |advantage (native k) (dimension k) (publicSamples k) (fresh k) D -
          changeAt (native k) (publicSamples k) D e (fresh k) (fun s ↦ Y (pick s))| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := selected P N hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u Y pick
  exact (compare _ _ _ _ _ _).trans
    (h k L hd u (fun i ↦ tangentAt (native k) (publicSamples k) u (Y i)) pick)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
