import FormalProof4FHE.LWE.GSWOneCircularMaskCellFamily

/-! # Effect of a single mask shift conditional on the secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Coins" => Fin (errorCount g n p) → ZMod q
local notation "J" => jointLayout g n p

def phase (s : Bits n) (c : Fin M) (z : ZMod q) : Fin M → ZMod q :=
  fun u ↦ if u = c then (J).coordinate c |>.elim 0
    (fun i ↦ binaryEmbed s i * (z * (J).weight c)) else 0

theorem phase_eq (s : Bits n) (c : Fin M) (z : ZMod q) :
    vecMul (binaryEmbed s) (shift g p {c} (fun _ ↦ z)).1 = phase g p s c z := by
  funext u
  simp only [vecMul, dotProduct, entry, phase]
  by_cases h : u = c
  · cases (J).coordinate c <;> simp [h, mul_ite]
  simp [h]

theorem conditional (s : Bits n) (c : Fin M) (z : ZMod q) :
    evalDist (Twin.fixed χ M s >>= Complement.mark g p
      (fun X ↦ D (modify g p c z X)) s) =
    evalDist (Twin.fixed χ M s >>= fun X ↦
      Complement.mark g p D s (X - (0, phase g p s c z))) := by
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let H := shift g p {c} (fun _ ↦ z)
  let E := Equiv.addRight H.1
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have he : E A = A + H.1 := rfl
  have hp : vecMul (binaryEmbed s) H.1 = phase g p s c z := phase_eq g p s c z
  simp only [Complement.mark, liftObserver, modify, readView_storeTranscript, he, vecMul_add, hp]
  have ht : (A, vecMul (binaryEmbed s) A + f) + stamp g p s + H =
      (A + H.1, vecMul (binaryEmbed s) A + phase g p s c z + f) -
        (0, phase g p s c z) + stamp g p s := by
    apply Prod.ext
    · simp [add_right_comm]
    · simp [H, bodies, add_right_comm]
  rw [ht]

theorem inactive (s : Bits n) (c : Fin M) (z : ZMod q)
    (h : ∀ i, (J).coordinate c = some i → s i = false) :
    evalDist (Twin.fixed χ M s >>= Complement.mark g p
      (fun X ↦ D (modify g p c z X)) s) =
    evalDist (Twin.fixed χ M s >>= Complement.mark g p D s) := by
  have hz : phase g p s c z = 0 := by
    funext u
    cases he : (J).coordinate c with
    | none => simp [phase, he]
    | some i => simp [phase, he, binaryEmbed, h i he]
  rw [conditional, hz, show ((0,0) : Raw) = 0 from rfl]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
