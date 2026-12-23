import FormalProof4FHE.LWE.GSWOneCircularComplementEntries

/-! # Absorbing the actual gadget masks using independent scalar shifts -/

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

def owner : Fin M → Option (Fin n) :=
  Fin.addCases (fun _ ↦ none) fun k ↦ some (selfKeyPosition n g.levels k).1

def linear : Masks q n M :=
  fun i c ↦ if owner g p c = some i ∧ (J).coordinate c = none then (J).weight c else 0

theorem body (s : Bits n) :
    vecMul (binaryEmbed s) (linear g p) = (stamp g p s).2 := by
  funext c
  have hm : jointMessages g s c = (owner g p c).elim 0 (binaryEmbed s) := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c <;>
      simp [jointMessages, owner, selfKeyMessages]
  simp only [stamp, bodyShift, hm, vecMul, dotProduct, linear]
  cases ho : owner g p c with
  | none => simp
  | some i =>
    by_cases h : (J).coordinate c = none <;> simp [h, mul_ite]

def pad (y : Coins) : Raw := (maskShift J y, 0)

theorem pad_add (y z : Coins) :
    pad g p (y+z) = pad g p y + pad g p z := by
  apply Prod.ext
  · ext i c
    change maskShift J (y+z) i c = maskShift J y i c + maskShift J z i c
    simp [maskShift, add_mul]; split <;> simp
  · simp [pad]

theorem pad_zero : pad g p (0 : Coins) = 0 := by
  apply Prod.ext
  · ext i c
    simp [pad, maskShift]
  · rfl

def shift (S : Groups M) (y : Coins) : Raw :=
  pad g p (fun c ↦ if c ∈ S then y c else 0)

def test (S : Groups M) (y : Coins) (X : StoredView g n p) :=
  liftObserver g n p D (readView g (maskingView g X) + shift g p S y)

def averaged (S : Groups M) := Color.mix (test g p D S)

noncomputable def value (S : Groups M) :=
  score (real g n p χ) (averaged g p D S)

theorem origin : value χ g p D ∅ = score (real g n p χ) D := by
  rw [value, averaged, Square.mix_score]
  refine Eq.trans ?_ (Finset.expect_const (s := Finset.univ (α := Coins)) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [Complement.real_score, Complement.real_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (score (Twin.fixed χ M s))
  funext X
  have hz : shift g p ∅ y = 0 := by
    have he : (fun c ↦ if c ∈ (∅ : Groups M) then y c else 0) = (0 : Coins) := by funext c; simp
    rw [shift, he, pad_zero]
  simp only [Complement.mark, test, liftObserver, readView_storeTranscript, hz, add_zero]

def simulate (y : Coins) (X : Raw) :=
  liftObserver g n p D (X + pad g p y - (linear g p, 0))

theorem translate (s : Bits n) (y : Coins) :
    evalDist (Twin.fixed χ M s >>= Complement.mark g p (test g p D Finset.univ y) s) =
      evalDist (Twin.fixed χ M s >>= simulate g p D (y + jointMessages g s)) := by
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let P := Equiv.addRight (linear g p (n := n))
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hp : P A = A + linear g p := rfl
  simp only [Complement.mark, test, liftObserver, readView_storeTranscript, shift,
    Finset.mem_univ, ite_true, simulate, hp, vecMul_add, body, pad_add]
  have he : (A, vecMul (binaryEmbed s) A + f) + stamp g p s + pad g p y =
      (A + linear g p, vecMul (binaryEmbed s) A + (stamp g p s).2 + f) +
        (pad g p y + pad g p (jointMessages g s)) - (linear g p, 0) := by
    apply Prod.ext
    · change A + (stamp g p s).1 + (pad g p y).1 =
        A + linear g p + ((pad g p y).1 + (stamp g p s).1) - linear g p
      abel
    · simp [pad, add_right_comm]
  rw [he]

def endpoint := Color.mix (simulate g p D)

theorem final_score :
    value χ g p D Finset.univ = score (LearningWithErrors.distr (binary n M χ)) (endpoint g p D) := by
  rw [value, averaged, Square.mix_score, Flip.Original.real_score]
  simp_rw [Complement.real_score]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [endpoint, Square.mix_score]
  refine Fintype.expect_equiv (Equiv.addRight (jointMessages (p := p) g s)) _ _ fun y ↦ ?_
  unfold score
  rw [probOutput_congr rfl (translate χ g p D s y)]
  rfl

def challenge := signed 0 (endpoint g p D) (liftObserver g n p D)

theorem endpoint_gap :
    value χ g p D Finset.univ - score (zero g n p χ) D =
      2 * delta (LearningWithErrors.distr (binary n M χ))
        (LearningWithErrors.uniformDistr (binary n M χ)) (challenge g p D) := by
  have hu (y : Coins) : score ($ᵗ Raw) (simulate g p D y) = score ($ᵗ Raw) (liftObserver g n p D) := by
    let E := (Equiv.addRight (pad g p y)).trans (Equiv.subRight (linear g p, 0))
    unfold score
    rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= simulate g p D y) =
      evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
        evalDist_bind_bijective_uniform_cross E E.bijective _)]
  have hi : score ($ᵗ Raw) (endpoint g p D) = score ($ᵗ Raw) (liftObserver g n p D) := by
    rw [endpoint, Square.mix_score]
    simp only [hu, Finset.expect_const Finset.univ_nonempty]
  rw [final_score, Complement.zero_score, ← Flip.Original.real_score, challenge, delta_signed,
    delta, delta, show LearningWithErrors.uniformDistr (binary n M χ) = ($ᵗ Raw) from
      AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _, hi]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
