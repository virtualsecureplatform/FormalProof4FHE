import FormalProof4FHE.LWE.GSWOneCircularComplementSingleFamily

/-! # Matrix semantics of the public control complement -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

open GSWPublicKey GSWAccumulator Flip
variable (S : Groups n) (X : StoredView g n p)

theorem mask_entry (Y : Raw) (i : Fin n) (c : Fin M) :
    (flipRaw g p S Y).1 i c = reflect (flag g p S c) (Y.1 i c) +
      (stamp g p (indicator S)).1 i c := rfl

theorem body_entry (Y : Raw) (c : Fin M) :
    (flipRaw g p S Y).2 c = reflect (flag g p S c) (Y.2 c) +
      (stamp g p (indicator S)).2 c := rfl

theorem public_unchanged :
    publicKeyView (publicMap g p S X).1 = publicKeyView X.1 := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;>
    simp [publicMap, storeTranscript, GSWOperations.ciphertextMatrix] <;>
    first | erw [body_entry] | erw [mask_entry]
  all_goals simp [readView, maskingView, GSWMasking.tableOfPublicKey, publicColumn,
      stamp, flag, reflect, maskShift, bodyShift, jointMessages]

theorem control_eq (v : Fin n) :
    ciphertextView g ((publicMap g p S X).2.get v) =
      if v ∈ S then GSWGadget.gadget g (n+1) - ciphertextView g (X.2.get v)
      else ciphertextView g (X.2.get v) := by
  ext r c
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective c
  by_cases hv : v ∈ S <;>
    refine Fin.cases ?_ (fun i ↦ ?_) r <;>
    refine Fin.cases ?_ (fun j ↦ ?_) a <;>
    simp [publicMap, storeTranscript, GSWOperations.ciphertextMatrix, hv] <;>
    first | erw [body_entry] | erw [mask_entry]
  all_goals
    simp [-finProdFinEquiv_symm_apply, readView, maskingView, controlColumn, stamp, flag, reflect,
      maskShift, bodyShift, jointMessages, selfKeyMessages, selfKeyPosition, jointLayout,
      selfKeyLayout, indicator, binaryEmbed, hv, GSWGadget.gadget, sub_eq_add_neg, add_comm]
  · exact fun he ↦ False.elim (Fin.succ_ne_zero _ he.symm)
  · split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
