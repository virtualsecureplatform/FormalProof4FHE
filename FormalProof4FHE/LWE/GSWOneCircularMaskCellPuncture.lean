import FormalProof4FHE.LWE.GSWOneCircularMaskCellPhase

/-! # Replacing the chosen gadget column by an ordinary LWE column -/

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

def puncture (s : Bits n) (c : Fin M) : Raw :=
  (fun i u ↦ if u = c then 0 else (stamp g p s).1 i u,
   fun u ↦ if u = c then 0 else (stamp g p s).2 u)

def repair (c : Fin M) : Raw :=
  (fun i u ↦ if u = c ∧ owner g p c = some i then (J).weight c else 0, 0)

def offset (U : Raw) (X : Raw) := liftObserver g n p D (X + U)

theorem absorb (s : Bits n) (U V : Raw)
    (h : vecMul (binaryEmbed s) U.1 - U.2 = vecMul (binaryEmbed s) V.1 - V.2) :
    score (Twin.fixed χ M s) (offset g p D U) =
      score (Twin.fixed χ M s) (offset g p D V) := by
  unfold score
  suffices he : evalDist (Twin.fixed χ M s >>= offset g p D U) =
      evalDist (Twin.fixed χ M s >>= offset g p D V) by rw [probOutput_congr rfl he]
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let E := Equiv.addRight (U.1 - V.1)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have he : E A = A + (U.1 - V.1) := rfl
  unfold offset
  congr 2
  apply Prod.ext
  · change A + U.1 = E A + V.1
    rw [he]; abel
  · change vecMul (binaryEmbed s) A + f + U.2 = vecMul (binaryEmbed s) (E A) + f + V.2
    rw [he, vecMul_add, vecMul_sub]
    have ht : vecMul (binaryEmbed s) U.1 - vecMul (binaryEmbed s) V.1 = U.2 - V.2 := by
      rw [sub_eq_iff_eq_add.mp h]; abel
    rw [ht]; abel

theorem active_phase (s : Bits n) (c : Fin M) (i : Fin n)
    (hi : (J).coordinate c = some i) (hs : s i = true) :
    vecMul (binaryEmbed s) (stamp g p s).1 - (stamp g p s).2 =
      vecMul (binaryEmbed s) (puncture g p s c + repair g p c).1 -
        (puncture g p s c + repair g p c).2 := by
  have hm : jointMessages g s c = (owner g p c).elim 0 (binaryEmbed s) := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun j ↦ ?_) (fun k ↦ ?_) c <;>
      simp [jointMessages, owner, selfKeyMessages]
  rw [Prod.fst_add, vecMul_add]
  funext u
  by_cases hu : u = c
  · subst u
    cases ho : owner g p c with
    | none => simp [vecMul, dotProduct, puncture, repair, stamp, maskShift, bodyShift,
        hi, hm, ho]
    | some j =>
      simp [vecMul, dotProduct, puncture, repair, stamp, maskShift, bodyShift,
        hi, hm, ho, mul_ite]
      simp [binaryEmbed, hs]
  simp [vecMul, dotProduct, puncture, repair, hu]

noncomputable def contrast (s : Bits n) (c : Fin M) (z : ZMod q) (U : Raw) :=
  score (Twin.fixed χ M s) (offset g p D U) -
    score (Twin.fixed χ M s) (offset g p D (U + shift g p {c} (fun _ ↦ z)))

theorem replace_column (s : Bits n) (c : Fin M) (z : ZMod q) :
    contrast χ g p D s c z (stamp g p s) =
      contrast χ g p D s c z (puncture g p s c + repair g p c) := by
  by_cases h : ∃ i, (J).coordinate c = some i ∧ s i = true
  · obtain ⟨i, hi, hs⟩ := h
    have he := active_phase g p s c i hi hs
    unfold contrast
    rw [absorb χ g p D s _ _ he]
    congr 1
    apply absorb
    simp only [Prod.fst_add, Prod.snd_add, vecMul_add, add_sub_add_comm, he]
  have hz : phase g p s c z = 0 := by
    funext u
    cases he : (J).coordinate c with
    | none => simp [phase, he]
    | some i =>
      have hs : s i = false := Bool.eq_false_iff.mpr fun hi ↦ h ⟨i,he,hi⟩
      simp [phase, he, binaryEmbed, hs]
  have ht (U : Raw) : contrast χ g p D s c z U = 0 := by
    apply sub_eq_zero.mpr
    apply absorb
    rw [Prod.fst_add, Prod.snd_add, vecMul_add, phase_eq, hz, bodies, add_zero, add_zero]
  rw [ht, ht]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
