import FormalProof4FHE.LWE.GSWOneCircularNativeSketchSecurity

/-! # Partitioning labels into groups and combining response functions -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMenu
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (response observeBody body upperPart)
open NativeFixedBody (test fixed uniform)
open GSWQuadraticPreimageGSW
open NativeSketch (deviation residual centered charge total)
open NativeHints (reserve translated expose)

/-! ## An arbitrary number of labeled tests at a fixed security parameter -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k

variable (T : Finset (Fin (dimension k)))
local notation "S" => StoredParity.Circuit.wires k
local notation "Raw" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Test" => ViewObserver k

abbrev quota (i : ℕ) := 2 ^ NativeSketch.capacity i

theorem fits (hk : reserve k ≤ N) : 2 * quota k ≤ NativeHints.budget k := by
  have h := NativeHints.extra_fit k Finset.univ (b := NativeSketch.capacity k) (l := 0)
    (by rw [Finset.card_univ,Fintype.card_fin,NativeSketch.capacity,Nat.add_sub_of_le hk,add_zero])
    (Fin (quota k)) (by simp [quota])
  simpa only [NativeHints.Label,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Finset.compl_univ,Finset.card_empty,Fintype.card_fin,pow_zero,one_mul] using h

noncomputable def bias (s : Ks) (z : Raw) (f : Test) :=
  |score (translated k s z) f - score idealView f|

def Limit (m : ℕ) (ε : ℝ) :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ quota k →
    ∀ (a : Ks → L) (z : L → Raw) (f : L → Test), (∀ l, Mixture S (f l) m) →
      (𝔼 s, bias k s (z (a s)) (f (a s))) ≤ ε

theorem limit (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Limit i (P.eval i) (ε i) := by
  obtain ⟨ε,hε,h⟩ := NativeHints.stored_bound hl P
  refine ⟨fun i ↦ max (ε i) 0,fun _ ↦ le_max_right _ _,?_,?_⟩
  · refine negligible_of_le ?_ hε
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  filter_upwards [h,NativeSketch.room] with i hi hr
  intro L inst ht a z f hf
  exact (hi L ((Nat.mul_le_mul_left _ ht).trans (fits i hr)) a z f hf).trans (le_max_left _ _)

theorem chunks {m : ℕ} {ε : ℝ} (he : Limit k m ε)
    {L : Type} [Fintype L] (a : Ks → L) (z : L → Raw) (f : L → Test)
    (hf : ∀ l, Mixture S (f l) m) :
    (𝔼 s, bias k s (z (a s)) (f (a s))) ≤
      ((Fintype.card L / quota k + 1 : ℕ) : ℝ) * ε := by
  let q := quota k
  let d := Fintype.card L / q + 1
  have hq : 0 < q := by unfold q quota; positivity
  have hd : Fintype.card L ≤ Fintype.card (Fin d × Fin q) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact (Nat.lt_mul_div_succ (Fintype.card L) hq).le
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hd
  have : Nonempty L := ⟨a (fun _ ↦ false)⟩
  let b (j : Fin d) (l : Fin q) := Function.invFun g (j,l)
  let t := fun s ↦ (g (a s)).2
  let W (s : Ks) j := bias k s (z (b j (t s))) (f (b j (t s)))
  calc
    _ ≤ 𝔼 s, ∑ j, W s j := by
      refine Finset.expect_le_expect fun s _ ↦ ?_
      have hi := Finset.single_le_sum (f := W s)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (g (a s)).1)
      simpa only [W,b,t,Prod.mk.eta,Function.leftInverse_invFun g.injective (a s)] using hi
    _ ≤ ∑ _ : Fin d, ε := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun j _ ↦ he (Fin q) (Fintype.card_fin q).le t
        (z ∘ b j) (f ∘ b j) (fun _ ↦ hf _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem many {m : ℕ} {ε : ℝ} (he : Limit k m ε) (hε : 0 ≤ ε)
    {L : Type} [Fintype L] (a : Ks → L) (z : L → Raw) (f : L → Test)
    (hf : ∀ l, Mixture S (f l) m) {r : ℝ} (hr : Fintype.card L ≤ r) :
    (𝔼 s, bias k s (z (a s)) (f (a s))) ≤ (r / (quota k : ℝ) + 1) * ε := by
  refine (chunks k he a z f hf).trans (mul_le_mul_of_nonneg_right ?_ hε)
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add ?_ le_rfl
  have hq : 0 < (quota k:ℝ) := by unfold quota; positivity
  rw [le_div_iff₀ hq,← Nat.cast_mul]
  exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans hr

end

/-! ## Representing one conditional test by a controlled linear combination -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

local notation "Test" => ViewObserver k

def Spans {L : Type} [Fintype L] (f : Test) (x : Body) (y : L → Body) (a : ℝ) :=
  ∃ w : L → ℝ, (∑ l, |w l|) ≤ a ∧ ∀ A, centered k f x A = ∑ l, w l * centered k f (y l) A

theorem one {L : Type} [Fintype L] (f : Test) (x : Body) (y : L → Body) (l : L)
    (h : centered k f x = centered k f (y l)) : Spans k f x y 1 := by
  refine ⟨fun t ↦ if l = t then 1 else 0,?_,?_⟩
  · simp [apply_ite abs]
  intro A
  simp [h,ite_mul]

theorem linear_sum {I L : Type} [Fintype I] (D : ProbComp I) (J : Finset L) (w : L → ℝ)
    (g : L → I → ℝ) :
    expectation D (fun i ↦ ∑ l ∈ J, w l * g l i) = ∑ l ∈ J, w l * expectation D (g l) := by
  induction J using Finset.induction_on with
  | empty => simp [expectation_const]
  | @insert l J h ih =>
    simp only [Finset.sum_insert h,expectation_add,expectation_const_mul,ih]

theorem extremal {L : Type} [Fintype L] [Nonempty L] (p : Fin N) (f : Test)
    (s : Ks) (v b x : Body) (y : L → Body) {a : ℝ} (hs : Spans k f x y a) :
    ∃ l, |residual k p f s v b x| ≤ a * |residual k p f s v b (y l)| := by
  obtain ⟨w,hw,h⟩ := hs
  let g (l : L) e := 𝔼 A, centered k f (y l)
    (A + NativeFixedBody.patch k p (b-(binaryEmbed s ᵥ* A + v + e)))
  have hi : residual k p f s v b x = ∑ l, w l * residual k p f s v b (y l) := by
    simp only [NativeSketch.residual_eq]
    rw [← linear_sum Noise Finset.univ w g]
    simp only [h,g,Finset.expect_sum_comm,Finset.mul_expect]
  let F := fun l ↦ |residual k p f s v b (y l)|
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨l,?_⟩
  rw [hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hl t ht) (abs_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMenu
