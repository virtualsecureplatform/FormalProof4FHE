import FormalProof4FHE.LWE.GSWOneCircularReorderCenter

/-! # All products incident to a selected set of hidden coordinates -/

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

variable {m l : ℕ} (h : Fin m ⊕ Fin l ≃ Fin d)

def leftBits (s : Bits d) : Bits d :=
  join h Bool (((join h Bool).symm s).1, fun _ ↦ false)

def rightBits (b : Bits l) : Bits d :=
  join h Bool (fun _ ↦ false,b)

omit [NeZero q] in
theorem partition_hidden (s : Bits d) :
    (Restriction.hidden e s : Fin n → ZMod q) -
      Restriction.hidden e (rightBits h ((join h Bool).symm s).2) =
        Restriction.hidden e (leftBits h s) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (join h Bool).surjective s
  unfold leftBits rightBits
  rw [Equiv.symm_apply_apply]
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inr j => simp [Restriction.hidden,join]
  | inl j =>
    obtain ⟨u,rfl⟩ := h.surjective j
    cases u <;> simp [Restriction.hidden,join,binaryEmbed]

def incident (s : Bits d) :=
  Restriction.internal e g p s - Restriction.internal e g p (leftBits h s)

theorem represent_incident {L : ℕ} (hc : 2^l ≤ L) :
    ∃ (t : Fin L → Half) (pick : Bits d → Fin L),
      incident g p e h = fun s ↦ phase g p (t (pick s)) s := by
  have hc' : Fintype.card (Bits l) ≤ L := by simpa [Bits,Fintype.card_fun] using hc
  let enc : Bits l ↪ Fin L := (Fintype.equivFin (Bits l)).toEmbedding.trans
    (Fin.castLEEmb hc')
  let dec := Function.invFun enc
  refine ⟨fun i ↦ tangentAt g p e (Restriction.hidden e (rightBits h (dec i))),
    fun s ↦ enc ((join h Bool).symm s).2,?_⟩
  funext s
  dsimp only
  rw [show dec (enc ((join h Bool).symm s).2) = _ from
    Function.leftInverse_invFun enc.injective _, evaluate,partition_hidden]
  rfl

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem incident_secure {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k)
        (m l : ℕ) (h : Fin m ⊕ Fin l ≃ Fin (r k)), 2^l ≤ N.eval k →
        |gapAt (native k) (publicSamples k) D e (fresh k)
          (incident (native k) (publicSamples k) e h)| ≤ ε k := by
  obtain ⟨ε,hε,hu⟩ := selected P N hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u m l v hc
  obtain ⟨t,pick,he⟩ := represent_incident (native k) (publicSamples k) u v hc
  rw [he]
  exact hu k L hd u t pick

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
