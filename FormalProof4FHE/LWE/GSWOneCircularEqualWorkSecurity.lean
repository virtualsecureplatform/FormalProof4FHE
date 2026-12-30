import FormalProof4FHE.LWE.GSWOneCircularLiveBlockSecurity
import FormalProof4FHE.LWE.GSWOneCircularSharedLiftSecurity

/-! # A common gate cap for ordinary LWE and reusable GSW -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EqualWork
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
open LiftBlock (Ordinary value slack)
open LiftBudget (Short)
open FiniteWork (Check)
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open LiveBlock (Enough)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredParity.Circuit.View k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
variable {w ρ d t z b a j : ℕ} {ε : ℝ}
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (fresh k)

/-! ## An equal work bound for the actual two-stage challenge -/

/-- All parameters here are integer checks. In particular, the
ordinary LWE assumption has its own sample count t and the same
Boolean gate cap b as the GSW conclusion. -/
structure CheckAll (d b t w ρ z a j : ℕ) : Prop where
  native_check : Check k d (b+2) (z+4)
  lift_check : Short k w ρ (z+4)
  count_check : Enough w b a t
  exterior : a*j ≤ N-d
  rare : a*2^(z+4) ≤ 2^j

theorem errors (hc : CheckAll k d b t w ρ z a j) :
    loss k + (slack k w ρ + (a:ℝ)/2^j) ≤ 1 / 2^z ∧
    loss k + 2*(slack k w ρ + (a:ℝ)/2^j) ≤ 1 / 2^z := by
  have he := LiftBudget.extra k hc.native_check.positive hc.native_check.statistics hc.lift_check
  have ht := ConcreteBudget.small k hc.native_check.statistics
  have hp : 0 ≤ loss k := by unfold loss; positivity
  have hh : (1:ℝ)/2^z = 16*(1/2^(z+4):ℝ) := by
    rw [pow_add]
    ring
  have hm : (a:ℝ)/2^j ≤ 1/2^(z+4) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hc.rare
  rw [hh]
  constructor <;> linarith only [he,ht,hp,hm,show 0 ≤ (1/2^(z+4):ℝ) by positivity]

theorem indCPA (hc : CheckAll k d b t w ρ z a j) (hl : Ordinary d t w ρ b ε)
    (A : Attack) (ha : TwoStage.Bounded k A b) : bias k (fresh k) A ≤ ε + 1 / 2^z := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  unfold FiniteBlock.bias
  rw [probOutput_congr (rfl : true = true) (operational_eq g N pub (fresh k) A)]
  change |score realView (challenge g N pub A) - 1/2| ≤ _
  rw [PublicChallenge.score_eq,← LiftView.fair k A]
  obtain ⟨f,hf,hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    (OneMessage.fits k ha) (feed k realView) (LiftView.target k)
  obtain ⟨T,V,hd,hv,hr⟩ := OneMessage.reads k hc.native_check.block hf
  have hh := LiftBudget.fits k hc.native_check.positive hc.lift_check
  have hg := LiveBlock.read k hh hl hc.count_check hc.exterior f hf T V hd hv hr
  exact hu.trans (hg.trans (by linarith only [(errors k hc).1]))

/-! ## Stored comparison and the combined security theorem -/

theorem stored (hc : CheckAll k d b t w ρ z a j) (hl : Ordinary d t w ρ b ε)
    (D : offer) (hD : Mixture S D b) : advantage g N pub (fresh k) D ≤ 2*ε + 1 / 2^z := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf,hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hD realView zeroView
  let F (X : Input) := f X.1
  have hF : Builds (PublicChallenge.inputs k) {F} (b+3) :=
    (LiftGame.forget k hf).budget (Nat.le_add_right _ _)
  have hd := FiniteWork.fits k hc.native_check.block
  obtain ⟨T,V,ha,hv,he⟩ := OneMessage.reads k hc.native_check.block hF
  have hh := LiftBudget.fits k hc.native_check.positive hc.lift_check
  have hr := LiveBlock.read k hh hl hc.count_check hc.exterior F hF T V ha hv he
  have hz := LiveBlock.translate k hh hl hc.count_check hc.exterior F hF univ (by simpa using hd) 0
    (fun _ ↦ LiftView.plain_zero k) (fun _ ↦ SparseShift.zero k) (fun _ _ _ ↦ rfl)
  have he' (t : Tape) (X : view) : F (candidates k t X) = f X := rfl
  rw [PublicChallenge.average] at hr
  simp only [he',expect_const univ_nonempty] at hr
  simp only [value,Function.comp_apply,he',expect_const univ_nonempty] at hz
  rw [← zero_law,abs_sub_comm] at hz
  refine hu.trans ((abs_sub_le _ _ _).trans ((add_le_add hr hz).trans ?_))
  linarith only [(errors k hc).2]

/-- The single computational hypothesis concerns ordinary binary
LWE with t samples and input width w. It is invoked once for the
operational game and twice for the stored comparison. -/
theorem family (hc : CheckAll k d b t w ρ z a j) (hl : Ordinary d t w ρ b ε) :
    Operational.Correct k (fresh k) ∧
    (∀ A : Attack, TwoStage.Bounded k A b → bias k (fresh k) A ≤ ε + 1 / 2^z) ∧
    (∀ F : offer, Mixture S F b → advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z) :=
  ⟨FiniteWork.correct k hc.native_check,indCPA k hc hl,stored k hc hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.EqualWork
