import FormalProof4FHE.LWE.GSWOneCircularReorderIncident

/-! # Conditional security for messages determined by the exterior bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Input" => BatchTranscript (ZMod q) d (M+M)

variable (χ : ProbComp (ZMod q)) (Y : Bits n → Bits n)

def ignores : Prop :=
  ∀ (a : Bits d) (b : Bits (n-d)), Y (join e Bool (a,b)) =
    Y (join e Bool (fun _ ↦ false,b))

def observeAt (s : Bits n) := Complement.test g p D (Y s)

theorem exterior_test (hy : ignores e Y) :
    delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ))
      (Prefix.padWith e (observeAt g p D Y)) =
        (𝔼 s, (effect χ g p D s (Y s))^2) / 16 := by
  let K := observeAt g p D Y
  have hr := Prefix.realWith e χ K (by intro a b; unfold K observeAt; rw [hy])
  have hu := Prefix.uniformWith e χ K
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ K x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= K s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  have h (s : Bits n) : score (Twin.fixed χ (M+M) s) (K s) =
      1/2 + (effect χ g p D s (Y s))^2 / 16 := by
    unfold K observeAt
    obtain ⟨T,ht⟩ := (guessAt s).surjective (Y s)
    rw [← ht]
    exact exact_score χ g p D s T
  have hz (s : Bits n) : score ($ᵗ Wide) (K s) = 1/2 := Square.check_uniform _
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (K s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ Wide) (K (join e Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  simp_rw [h,hz]
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    add_sub_cancel_left,Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

theorem exterior_bound (hy : ignores e Y) (b : ℝ)
    (hb : ∀ z, LearningWithErrors.realAdvantage (binary d (M+M) χ) (test g p D e z) ≤ b) :
    (𝔼 s, (effect χ g p D s (Y s))^2) ≤ 4*b := by
  let X := LearningWithErrors.distr (binary d (M+M) χ)
  let U := LearningWithErrors.uniformDistr (binary d (M+M) χ)
  have ht : 4 * |delta X U (Prefix.padWith e (observeAt g p D Y))| ≤ b := by
    have hm {ι : Type} [Fintype ι] (C : ProbComp ι) (K : Input → ι → ProbComp Bool)
        (h : ∀ i, 4 * |delta X U (fun w ↦ K w i)| ≤ b) :
        4 * |delta X U (fun w ↦ C >>= K w)| ≤ b :=
      mixture X U C (fun i w ↦ K w i) b h
    unfold Prefix.padWith observeAt
    apply hm ($ᵗ Bits (n-d))
    intro a
    apply hm ($ᵗ Masks q (n-d) (M+M))
    intro B
    simp only [pad_add]
    simp only [advantage_eq_boolDistAdvantage] at hb
    exact translated g p D e X U b hb _ _
  unfold X U at ht
  rw [exterior_test g p D e χ Y hy] at ht
  linarith [le_abs_self ((𝔼 s, (effect χ g p D s (Y s))^2) / 16)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
