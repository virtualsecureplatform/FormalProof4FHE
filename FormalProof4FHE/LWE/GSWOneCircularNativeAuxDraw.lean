import FormalProof4FHE.LWE.GSWOneCircularNativeHintsGroupMap
import FormalProof4FHE.LWE.GSWOneCircularStoredParitySplice

/-! # A shared auxiliary LWE batch as a random function of the secret -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAux
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "im" => HelperEntropy.Image k

section

local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)
def bits (i : ℕ) := width (atRoot i) * dimension (atRoot i)

theorem image_card : Fintype.card (im) = 2^bits k := by
  simp only [HelperEntropy.Image,Fintype.card_fun,Fintype.card_fin,ZMod.card,bits,pow_mul]
  rw [show modulus (atRoot k) = 2^width (atRoot k) by unfold modulus; rfl]

def draw (hk : atRoot k ≤ k) : ProbComp (Ks → Obs) := do
  let C ← $ᵗ Projection k
  let c ← $ᵗ Matrix (Fin N) (Fin M) U
  let h ← $ᵗ Recycle.Coins (m) M
  let H ← $ᵗ Base k
  let E ← matrixErrorSampler N (m) (narrow (atRoot k))
  let e ← ProbComp.sampleIID M (fresh k)
  return fun s ↦ (expand (modulus k) c h (C * H + E),
    compressed (modulus_split k hk) h H (binaryEmbed s ᵥ* C) + e)

def Short (F : Ks → Obs) := ∃ (a : Ks → im) (v : im → Obs), ∀ s, F s = v (a s)

theorem draw_short (hk : atRoot k ≤ k) (F : Ks → Obs) (hF : F ∈ support (draw k hk)) :
    Short k F := by
  simp only [draw,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hF
  obtain ⟨C,_,c,_,h,_,H,_,E,_,e,_,rfl⟩ := hF
  exact ⟨fun s ↦ binaryEmbed s ᵥ* C,
    fun z ↦ (expand (modulus k) c h (C * H + E),
      compressed (modulus_split k hk) h H z + e),fun _ ↦ rfl⟩

noncomputable def point (hk : atRoot k ≤ k) (s : Ks) (G : Obs → Bool) :=
  expectation (draw k hk) fun F ↦ flag (G (F s) = true)

theorem point_formula (hk : atRoot k ≤ k) (s : Ks) (G : Obs → Bool) :
    point k hk s G = 𝔼 C, cell k hk G C (binaryEmbed s ᵥ* C) := by
  simp only [point,draw,Span.bind_E,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,cell]

theorem model_point (hk : atRoot k ≤ k) (F : Test k) :
    model k hk F = 𝔼 s, point k hk s (F s) := by
  simp only [model_eq,point_formula]
  rw [Finset.expect_comm]

def compressedView (hk : atRoot k ≤ k) (s : Ks) (z : Obs) : ProbComp O :=
  (fun F ↦ save (F s + z)) <$> draw k hk

theorem point_read (hk : atRoot k ≤ k) (s : Ks) (d : O → Bool) (z : Obs) :
    Extrapolate.score (compressedView k hk s z) (fun x ↦ pure (d x)) =
      point k hk s (NativeHints.read k d z) := by
  simp only [Extrapolate.score,compressedView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,Amplify.pure_flag,expectation_pure]
  rfl

end

/-! ## A uniform compression bound for randomized observers chosen per secret -/

theorem point_choose (hk : atRoot k ≤ k) (s : Ks) (G : Obs → Bool) :
    point k hk s (NativeHints.choose k false G) = 1 - point k hk s G := by
  have hh (X : Obs) :
      flag (NativeHints.choose k false G X = true) = 1 - flag (G X = true) := by
    cases h : G X <;> simp [flag,NativeHints.choose,h]
  simp only [point,hh,SquaredBias.expectation_sub,expectation_const]

theorem absolute_comparison (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (F : HelperEntropy.Test i),
        HelperEntropy.Fits i F (P.eval i) →
        (𝔼 s, |fixed i s (F s) - point i hk s (F s)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := compare_both hl (P+1)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro hk F hf
  let r := fun s ↦ fixed i s (F s) - point i hk s (F s)
  let G := fun s ↦ NativeHints.choose i (decide (0 ≤ r s)) (F s)
  have hg : HelperEntropy.Fits i G ((P+1).eval i) := by
    intro s
    simp only [G,NativeHints.choose,Polynomial.eval_add,Polynomial.eval_one]
    split
    · exact (hf s).budget (Nat.le_succ _)
    exact combine (hf s) (.constant _ false) fun u _ ↦ !u
  have hm := (abs_le.mp (hi hk G hg)).2
  rw [← fixed_eq,model_point,← Finset.expect_sub_distrib] at hm
  refine le_trans (le_of_eq ?_) hm
  apply Finset.expect_congr rfl
  intro s _
  by_cases hs : 0 ≤ r s
  · simp only [G,decide_eq_true hs,NativeHints.choose,ite_true]
    exact abs_of_nonneg hs
  simp only [G,decide_eq_false hs,choose_fixed,point_choose]
  rw [abs_of_neg (lt_of_not_ge hs)]
  ring

theorem transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i)
        (z : Bits (dimension i) → HelperEntropy.Observation i)
        (d : Bits (dimension i) → ViewObserver i),
        (∀ s, Mixture (StoredParity.Circuit.wires i) (d s) (P.eval i)) →
        (𝔼 s, |Extrapolate.score (NativeHints.translated i s (z s)) (d s) -
          Extrapolate.score (compressedView i hk s (z s)) (d s)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := absolute_comparison hl (queryPoly P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro hk z d hd
  obtain ⟨f,hf,hm⟩ := for_labels id d hd (fun _ s ↦ NativeHints.translated i s (z s))
    (fun _ s ↦ compressedView i hk s (z s))
  refine hm.trans ?_
  simp only [id,read_fixed,point_read]
  exact hi hk (fun s ↦ NativeHints.read i (f s) (z s)) (fun s ↦ read_gates i P _ (hf s) _)

/-! ## An auxiliary label may choose the set and the observer together -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)
theorem sigma_budget {I : Type} [Fintype I] {l b : ℕ} (L : I → Type)
    [∀ i, Fintype (L i)] (hi : Fintype.card I ≤ 2^l)
    (h : ∀ i, 2 * (2^l * Fintype.card (L i)) ≤ b) :
    2 * Fintype.card (Σ i, L i) ≤ b := by
  by_cases he : (Finset.univ : Finset I).Nonempty
  · obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (fun i ↦ Fintype.card (L i)) he
    rw [Fintype.card_sigma]
    refine le_trans ?_ (h u)
    apply Nat.mul_le_mul_left
    refine (Finset.sum_le_sum hu).trans ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  rw [Fintype.card_sigma,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,
    mul_zero]
  exact Nat.zero_le _

theorem adaptive (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (l : ℕ), Fintype.card J ≤ 2^l →
      ∀ (a : Bits (dimension i) → J) (d : J → ViewObserver i),
        (∀ u, Mixture (StoredParity.Circuit.wires i) (d u) (P.eval i)) →
        (∀ u, DescribedAt i (d u) l) →
        (𝔼 s, difference i (d (a s)) s s) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := affine_messages hl P
  refine ⟨_,negligible_ofReal_add penalty_small he,?_⟩
  filter_upwards [h] with i hi
  intro J _ l hj a d hd ht
  choose L inst hc u A v ha using fun j ↦ approximation i (d j) (ht j)
  let _ : ∀ j, Fintype (L j) := inst
  let b := fun s ↦ (⟨a s,u (a s) s⟩ : Σ j, L j)
  have hm := hi _ (sigma_budget L hj hc) b (fun z ↦ A z.1 z.2)
    (fun z ↦ v z.1 z.2) (fun z ↦ d z.1) (fun z ↦ hd z.1)
  refine le_trans ?_ (add_le_add le_rfl hm)
  conv_rhs => lhs; rw [← Finset.expect_const
    (s := Finset.univ (α := Bits (dimension i))) Finset.univ_nonempty (penalty i)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add (ha (a s) s) le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAux
