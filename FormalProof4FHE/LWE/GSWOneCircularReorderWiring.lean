import FormalProof4FHE.LWE.GSWOneCircularReorderAdvice

/-! # Coordinate wiring for the fixed-advice narrow LWE test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Input" => BatchTranscript (ZMod q) d (M+M)
local notation "cut" => splitEquiv (ZMod q) n M M


def wire {m : ℕ} (W : BatchTranscript (ZMod q) d m)
    (j : Fin M → Fin m) (z : Raw) : Raw :=
  (fun i t ↦ (Sum.elim (fun a ↦ W.1 a (j t)) (fun _ ↦ 0) (e.symm i)) + z.1 i t,
    fun t ↦ W.2 (j t) + z.2 t)

theorem copy {m : ℕ} (W : BatchTranscript (ZMod q) d m)
    (j : Fin M → Fin m) (z : Raw) (i : Fin d) (t : Fin M) :
    (wire g p e W j z).1 (e (.inl i)) t = W.1 i (j t) + z.1 (e (.inl i)) t := by
  simp [wire]

theorem constant {m : ℕ} (W : BatchTranscript (ZMod q) d m)
    (j : Fin M → Fin m) (z : Raw) (i : Fin (n-d)) (t : Fin M) :
    (wire g p e W j z).1 (e (.inr i)) t = z.1 (e (.inr i)) t := by
  simp [wire]

theorem body {m : ℕ} (W : BatchTranscript (ZMod q) d m)
    (j : Fin M → Fin m) (z : Raw) (t : Fin M) :
    (wire g p e W j z).2 t = W.2 (j t) + z.2 t := rfl

theorem wires (x : Input) (z : Raw × Raw) :
    cut (pad e x) + z =
      (wire g p e x (Fin.castAdd M) z.1,wire g p e x (Fin.natAdd M) z.2) := by
  apply Prod.ext <;> apply Prod.ext
  · ext i j
    change (Sum.elim x.1 (0 : Masks q (n-d) (M+M)) (e.symm i) (Fin.castAdd M j)) + _ = _
    dsimp only [wire]
    cases e.symm i <;> rfl
  · rfl
  · ext i j
    change (Sum.elim x.1 (0 : Masks q (n-d) (M+M)) (e.symm i) (Fin.natAdd M j)) + _ = _
    dsimp only [wire]
    cases e.symm i <;> rfl
  · rfl

theorem calls (x : Input) (z : Raw × Raw) :
    test g p D e z x = (do
      let ok ← D (storeTranscript g (wire g p e x (Fin.castAdd M) z.1))
      if ok then D (storeTranscript g (wire g p e x (Fin.natAdd M) z.2)) else pure false) := by
  have h := wires g p e x z
  change (do
    let ok ← D (storeTranscript g ((cut (pad e x) + z).1))
    if ok then D (storeTranscript g ((cut (pad e x) + z).2)) else pure false) = _
  rw [h]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
