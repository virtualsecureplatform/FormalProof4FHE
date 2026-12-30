import FormalProof4FHE.LWE.GSWOneCircularSparseLiftSecurity
import FormalProof4FHE.LWE.GSWOneCircularOneMessageCircuit
import FormalProof4FHE.LWE.GSWOneCircularLiftWorkSecurity

/-! # Joint security with one additive circuit cost -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedLift
open OracleComp
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open Extrapolate (score)
open GSWAccumulator GSWMasking
open GSWQuadraticPreimageGSW (StoredAdversary)
open FiniteBlock (bias)
open Finset
open IntervalDepth (zero_law)
open PublicChallenge (levels candidates feed)
open LiftBlock (Ordinary value)
open LiftBudget (Short)
open FiniteWork (Check)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredParity.Circuit.View k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
variable {w ρ d t z b : ℕ} {ε : ℝ}
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (fresh k)

/-! ## One run of a bounded randomized adversary -/

/-- Prepare the key and both challenge ciphertexts once, then run
one fixed circuit for the adversary and the bit comparison. -/
def charge (w b : ℕ) := SparseShift.cost k w + (b+3)

theorem indCPA (hc : Check k d (b+2) (z+4)) (hs : Short k w ρ (z+4))
    (ht : charge k w b ≤ t) (hl : Ordinary d (M+C) w ρ t ε)
    (A : Attack) (ha : TwoStage.Bounded k A b) : bias k (fresh k) A ≤ ε + 1 / 2^z := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  unfold FiniteBlock.bias
  rw [probOutput_congr (rfl : true = true) (operational_eq g N pub (fresh k) A)]
  change |score realView (challenge g N pub A) - 1/2| ≤ _
  rw [PublicChallenge.score_eq,← LiftView.fair k A]
  obtain ⟨f,hf,hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    (OneMessage.fits k ha) (feed k realView) (LiftView.target k)
  obtain ⟨T,V,hd,hv,hr⟩ := OneMessage.reads k hc.block hf
  have hg := SparseLift.read k (LiftBudget.fits k hc.positive hs) (ε := ε)
    (fun j h ↦ hl j (h.budget ht)) f hf T V hd hv hr
  exact hu.trans (hg.trans (by linarith only [(LiftWork.errors k hc hs).1]))

/-! ## The stored game and both consequences together -/

theorem stored (hc : Check k d (b+2) (z+4)) (hs : Short k w ρ (z+4))
    (ht : SparseShift.cost k w + b ≤ t) (hl : Ordinary d (M+C) w ρ t ε)
    (D : offer) (hD : Mixture S D b) :
    advantage g N pub (fresh k) D ≤ 2*ε + 1 / 2^z := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf,hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hD realView zeroView
  let F (X : Input) := f X.1
  have hF : Builds (PublicChallenge.inputs k) {F} b := LiftGame.forget k hf
  have hb := FiniteWork.smaller k (FiniteWork.smaller k (FiniteWork.smaller k hc.block))
  have hd := FiniteWork.fits k hb
  obtain ⟨T,V,ha,hv,he⟩ := NativeSize.read_of_limit k hf hb
  have hl' : Ordinary d (M+C) w ρ (SparseShift.cost k w+b) ε :=
    fun a hg ↦ hl _ (hg.budget ht)
  have hh := LiftBudget.fits k hc.positive hs
  have hr := SparseLift.read k hh hl' F hF T V ha hv (fun _ ↦ he)
  have hz := SparseLift.translate k hh hl' F hF univ (by simpa using hd) 0
    (fun _ ↦ LiftView.plain_zero k) (fun _ ↦ SparseShift.zero k) (fun _ _ _ ↦ rfl)
  have he' (t : Tape) (X : view) : F (candidates k t X) = f X := rfl
  rw [PublicChallenge.average] at hr
  simp only [he',expect_const univ_nonempty] at hr
  simp only [value,Function.comp_apply,he',expect_const univ_nonempty] at hz
  rw [← zero_law,abs_sub_comm] at hz
  refine hu.trans ((abs_sub_le _ _ _).trans ((add_le_add hr hz).trans ?_))
  linarith only [(LiftWork.errors k hc hs).2]

theorem family (hc : Check k d (b+2) (z+4)) (hs : Short k w ρ (z+4))
    (ht : charge k w b ≤ t) (hl : Ordinary d (M+C) w ρ t ε) :
    Operational.Correct k (fresh k) ∧
    (∀ A : Attack, TwoStage.Bounded k A b → bias k (fresh k) A ≤ ε + 1 / 2^z) ∧
    (∀ F : offer, Mixture S F b → advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z) :=
  ⟨FiniteWork.correct k hc,indCPA k hc hs ht hl,
    stored k hc hs ((Nat.add_le_add_left (Nat.le_add_right b 3) _).trans ht) hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedLift
