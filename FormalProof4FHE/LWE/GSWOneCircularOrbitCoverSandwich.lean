import FormalProof4FHE.LWE.GSWOneCircularOrbitCoverEstimate

/-! # Averaging against upper and lower randomized protocols -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean act weight bias energy average)
open NativeSpan (applyRow matrix_kernel)
open NativeProtocol (Approx)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## One bounded low-rank response from each local mixture -/

section

variable {n b : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "Panel" => (moves L) → Bits n → ℝ

variable {I : Type} [Fintype I]

theorem mixture (u : Data) (p : I → ℝ) (B : I → Panel) :
    gap L u (fun e s ↦ ∑ i, p i * B i e s) = ∑ i, p i * gap L u (B i) := by
  simp only [gap,PermutationSpan.bias,Finset.mul_sum,Finset.expect_sum_comm,
    Finset.mul_expect]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.expect_congr rfl fun e _ ↦
    Finset.expect_congr rfl fun s _ ↦ ?_
  ring

theorem winner (p f : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ j, |∑ i, p i * f i| ≤ |f j| := by
  have h : (Finset.univ : Finset I).Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |f i|) h
  refine ⟨j,(Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc
    _ ≤ ∑ i, p i * |f j| := Finset.sum_le_sum fun i hi ↦ by
      rw [abs_mul,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hj i hi) (hn i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem choose_one (u : Data) (A : Panel) {r : ℕ} {ε : ℝ} (h : Approx A r ε) :
    ∃ B, Good L r B ∧ |gap L u A| ≤ |gap L u B| + variation L u * ε := by
  obtain ⟨I,hI,p,B,hp,hs,hr,hb,he⟩ := h
  obtain ⟨j,hj⟩ := winner p (fun i ↦ gap L u (B i)) hp hs
  have ht := error L u A (fun e s ↦ ∑ i, p i * B i e s) he
  rw [mixture] at ht
  refine ⟨B j,⟨hr j,hb j⟩,?_⟩
  linarith only [hj,(abs_sub_abs_le_abs_sub _ _).trans ht]

end

/-! ## A width measured on a uniform order and an independent orientation -/

section

variable {n b : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "C" => (Fintype.card G:ℝ)
local notation "Panel" => (moves L) → Bits n → ℝ
local notation "family" => ((Fin n → G) × G) → (moves L) → Bits n → ℝ

/-- Upper and lower approximations may use different public coins.
The mean width uses independent uniform permutations and orientations. -/
def Covers (r : ℕ) (ε δ : ℝ) (F : Panel) :=
  ∃ A B : Panel, Approx A r ε ∧ Approx B r ε ∧
    (∀ e s, A e s ≤ F e s ∧ F e s ≤ B e s) ∧ widthOf L A B ≤ δ

theorem exact_cover (F : Panel) {r : ℕ} {ε : ℝ} (h : Approx F r ε) :
    Covers L r ε 0 F :=
  ⟨F,F,h,h,fun _ _ ↦ ⟨le_rfl,le_rfl⟩,by simp [widthOf]⟩

theorem select_bound (u : Data) (F : Panel) {r : ℕ} {ε δ : ℝ} (h : Covers L r ε δ F) :
    ∃ B, Good L r B ∧ |gap L u F| ≤ |gap L u B| + variation L u * ε + δ := by
  obtain ⟨A,B,ha,hb,hf,hd⟩ := h
  rcases le_total 0 (gap L u F) with ht|ht
  · obtain ⟨W,hw,he⟩ := choose_one L u B hb
    have hh : widthOf L F B ≤ widthOf L A B :=
      Finset.expect_le_expect fun p _ ↦ Finset.expect_le_expect fun s _ ↦
        sub_le_sub le_rfl (hf p s).1
    have hu := (ordered L u F B (fun p s ↦ (hf p s).2)).trans (hh.trans hd)
    refine ⟨W,hw,?_⟩
    rw [abs_of_nonneg ht]
    linarith only [hu,(le_abs_self _).trans he]
  obtain ⟨W,hw,he⟩ := choose_one L u A ha
  have hh : widthOf L A F ≤ widthOf L A B :=
    Finset.expect_le_expect fun p _ ↦ Finset.expect_le_expect fun s _ ↦
      sub_le_sub (hf p s).2 le_rfl
  have hu := (ordered L u A F (fun p s ↦ (hf p s).1)).trans (hh.trans hd)
  refine ⟨W,hw,?_⟩
  rw [abs_of_nonpos ht]
  linarith only [hu,(neg_le_abs _).trans he]

theorem compare (F : family) {r : ℕ} {ε δ τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hr : Fintype.card (Code L) * C * r ≤ N*τ^2)
    (h : ∀ u, Covers L r ε δ (F u)) :
    |𝔼 u, gap L u (F u)| ≤ τ + 2*ε + δ := by
  choose B hb he using fun u ↦ select_bound L u (F u) (h u)
  have hw : (𝔼 u, |gap L u (B u)|) ≤ τ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hτ
    refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
    simp only [sq_abs]
    refine (mean_square L B hb).trans ?_
    rw [div_le_iff₀ (by positivity),mul_comm (τ^2)]
    exact hr
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun u _ ↦ he u).trans ?_)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,← Finset.expect_mul,
    Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (add_le_add hw (mul_le_mul_of_nonneg_right (variation_le L) hε)) le_rfl

theorem pull (F : Panel) {r : ℕ} {ε δ : ℝ} (h : Covers L r ε δ F) (a : Equiv.Perm (Bits n)) :
    Covers L r ε δ (fun p s ↦ F p (a s)) := by
  obtain ⟨A,B,ha,hb,hf,hd⟩ := h
  refine ⟨_,_,NativeProtocol.pull_approx ha id a,NativeProtocol.pull_approx hb id a,?_,?_⟩
  · exact fun p s ↦ hf p (a s)
  refine le_trans (le_of_eq ?_) hd
  unfold widthOf
  refine Finset.expect_congr rfl fun p _ ↦ Fintype.expect_equiv a _ _ ?_
  exact fun s ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
