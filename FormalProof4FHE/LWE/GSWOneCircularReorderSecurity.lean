import FormalProof4FHE.LWE.GSWOneCircularReorderFaithful

/-! # The remaining diagonal obligation for deterministic polynomial-size circuits -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open GSWSampling GSWStoredSecurityView Extrapolate Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

abbrev Key (k : ℕ) := StoredView (native k) (dimension k) (publicSamples k)

def Gates (f : ∀ k, Key k → Bool) (P : Polynomial ℕ) : Prop :=
  ∀ k, Builds (stored (native k) (publicSamples k) (dimension k) (width k)) {f k} (P.eval k)

def observe (f : ∀ k, Key k → Bool) (k : ℕ) : ViewObserver k := fun v ↦ pure (f k v)

theorem small_pure {P : Polynomial ℕ} {f : ∀ k, Key k → Bool} (hf : Gates f P) :
    Small (observe f) P := by
  intro k
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f k,fun _ ↦ zero_le_one,
    by simp, fun _ ↦ hf k, fun x ↦ ?_⟩
  simp [observe]

theorem choose_observer (D : ∀ k, ViewObserver k) {P : Polynomial ℕ} (hd : Small D P) :
    ∃ f, Gates f P ∧ ∀ k,
      advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) ≤
      advantage (native k) (dimension k) (publicSamples k) (fresh k) (observe f k) := by
  let _ : ∀ k, Fintype (Key k) := fun k ↦ Fintype.ofEquiv _
    (encoding (native k) (dimension k) (publicSamples k)).symm
  have ha (k : ℕ) := fix _ (hd k)
    (real (native k) (dimension k) (publicSamples k) (fresh k))
    (zero (native k) (dimension k) (publicSamples k) (fresh k))
  choose f hf hb using ha
  exact ⟨f,hf,hb⟩

def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ k, ViewObserver k), Small D P →
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k)))

def Residual : Prop :=
  ∀ (P : Polynomial ℕ) (f : ∀ k, Key k → Bool), Gates f P →
    negligible (fun k ↦ ENNReal.ofReal |Diagonal.high fits (observe f) k|)

theorem secure_iff (hl : Hard cubic) : Secure ↔ Residual := by
  constructor
  · intro hs P f hf
    exact (cubic_iff (observe f) (small_pure hf) hl).mp (hs P _ (small_pure hf))
  · intro hr P D hd
    obtain ⟨f,hf,hb⟩ := choose_observer D hd
    exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hb k))
      ((cubic_iff (observe f) (small_pure hf) hl).mpr (hr P f hf))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
