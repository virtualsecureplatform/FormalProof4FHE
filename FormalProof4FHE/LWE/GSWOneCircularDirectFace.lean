import FormalProof4FHE.LWE.GSWOneCircularDirectSquare

/-! # Fixing any mismatches outside a free coordinate set -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (A S : Groups n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)

def face (T : Groups n) := (A \ S) ∪ (S ∩ T)

def control (s : Bits n) :=
  Color.mix fun y : Bits n ↦ test g p D (guessAt (replace S s y) (A \ S))

def challenge (d : ℕ) : Prefix.Test q d (M+M) :=
  if h : d ≤ S.card then Prefix.padWith (layout h) (control g p D A S)
  else fun _ ↦ pure false

theorem select (s : Bits n) (T : Groups n) :
    guessAt (replace S s (guessAt s T)) (A \ S) = guessAt s (face A S T) := by
  funext i
  by_cases h : i ∈ S <;> simp [face, replace, guessAt, Parity.flipBy, Parity.combine, h]

theorem mix_score {α β : Type} [Fintype β] [SampleableType β] (P : ProbComp α)
    (T : β → α → ProbComp Bool) :
    score P (Color.mix T) = 𝔼 i, score P (T i) := by
  unfold score Color.mix
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem conditional (s : Bits n) :
    score (Twin.fixed χ (M+M) s) (control g p D A S s) =
      𝔼 T, (1/2 + (gap χ g p D s (face A S T))^2 / 16) := by
  rw [control, mix_score]
  symm
  refine Fintype.expect_equiv (guessAt s) _ _ fun T ↦ ?_
  rw [select, exact_score]

theorem null (s : Bits n) :
    score ($ᵗ Raw) (control g p D A S s) = 1/2 := by
  rw [control, mix_score]
  simp only [test, check_uniform, Finset.expect_const Finset.univ_nonempty]

noncomputable def average := 𝔼 T, energy χ g p D (face A S T)

theorem identity (hs : d ≤ S.card) :
    delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ)) (challenge g p D A S d) =
        average χ g p D A S / 16 := by
  have hr := Prefix.realWith (layout hs) χ (control g p D A S) (by
    intro x y
    unfold control
    simp_rw [independent hs x y])
  have hu := Prefix.uniformWith (layout hs) χ (control g p D A S)
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ control g p D A S x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= control g p D A S s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  rw [challenge, dite_eq_left hs]
  unfold delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (control g p D A S s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ Raw)
      (control g p D A S (join (layout hs) Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  simp_rw [conditional, null]
  rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_comm]
  simp only [average, energy, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    add_sub_cancel_left]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
