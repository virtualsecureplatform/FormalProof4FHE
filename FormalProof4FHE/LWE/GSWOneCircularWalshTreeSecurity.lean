import FormalProof4FHE.LWE.GSWOneCircularWalshTreeAdaptive

/-! # Adaptive parity queries on the full stored fresh key -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshTree

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

/-! ## Finite comparison and approximation by upper and lower trees -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}
open LeftoverHash (binarySubsetSum)
variable {b a u h w : ℕ} {δ : ℝ}
local notation "Test" => (Fin n → G) → G → Bits n → ℝ
open NativeBias (correlated independentMean)
open WalshBand (contrast)

theorem compare (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : u*2^(h+1) ≤ r)
    (ha : a+r ≤ n) (hj : ∀ T z, Tree a (J T z)) :
    |contrast D J| ≤ Fintype.card G * ((1/2:ℝ)^u + (1/2:ℝ)^u) := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ ho
  have hm := mean_radius χ ho ht hb hn hr
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  refine (Finset.expect_le_expect fun T _ ↦ (hj T z).bound (radius_bound _ h χ T) ha).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add hm hm

/-- The gap of the sandwich is evaluated under independent uniform bits. -/
def Bracket (b : ℕ) (δ : ℝ) (f : Fn) :=
  ∃ l u : Fn, Tree b l ∧ Tree b u ∧ (∀ s, l s ≤ f s) ∧ (∀ s, f s ≤ u s) ∧
    (𝔼 s, (u s - l s)) ≤ δ

theorem Tree.bracket {f : Fn} (h : Tree b f) : Bracket b 0 f :=
  ⟨f,f,h,h,fun _ ↦ le_rfl,fun _ ↦ le_rfl,by simp⟩

theorem Bracket.shift {f : Fn} (h : Bracket b δ f) (y : K) :
    Bracket b δ (fun s ↦ f (combine y s)) := by
  have hh (s : K) : combine y s = combine s y :=
    funext fun i ↦ by simp only [combine,Bool.xor_comm]
  obtain ⟨l,u,hl,hu,ht,hi,he⟩ := h
  simp only [hh]
  refine ⟨_,_,hl.translate y,hu.translate y,fun s ↦ ht _,fun s ↦ hi _,?_⟩
  refine le_trans (le_of_eq ?_) he
  apply Fintype.expect_equiv (Parity.flipBy y)
  intro s
  simp [Parity.flipBy,hh]

theorem ordered (D : G → G) (J L : Test) (h : ∀ T z s, J T z s ≤ L T z s) :
    (𝔼 s, correlated D J s) ≤ (𝔼 s, correlated D L s) ∧
    (𝔼 s, independentMean J s) ≤ 𝔼 s, independentMean L s :=
  ⟨Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦
    Finset.expect_le_expect fun _ _ ↦ h T _ s,
    Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun T _ ↦
    Finset.expect_le_expect fun z _ ↦ h T z s⟩

theorem sandwich (D : G → G) (J : Test)
    (hj : ∀ T z, Bracket a δ (J T z))
    (hc : ∀ L : Test, (∀ T z, Tree a (L T z)) → |contrast D L| ≤ B) :
    |contrast D J| ≤ B + δ := by
  choose L U hl hu hs ht he using hj
  obtain ⟨hr,hp⟩ := ordered D L J hs
  obtain ⟨hr',hp'⟩ := ordered D J U ht
  have ha : (𝔼 s, independentMean U s) - (𝔼 s, independentMean L s) ≤ δ := by
    simp only [independentMean,← Finset.expect_sub_distrib]
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun z _ ↦ he T z
  have h₁ := (abs_le.mp (hc L hl)).1
  have h₂ := (abs_le.mp (hc U hu)).2
  unfold contrast at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

end

/-! ## Comparison at the native fresh-key parameters -/

section

open Filter
open WalshBand (contrast term term_error scale_cancel pointwise)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "im" => HelperEntropy.Image k
local notation "Test" => (Fin N → im) → im → Bits N → ℝ
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "extra" => 64 * (NativeAux.bits k + k + 1) ≤ N/5
local notation "low" => NativeCube.lowBits k (height k)

theorem finite {δ : ℝ} (hr : readyAt) (ha : available k + reserve k ≤ N)
    (J : Test) (hj : ∀ T z, Bracket (available k) δ (J T z)) :
    |contrast low J| ≤ (Half + Half) + δ := by
  refine sandwich low J hj (fun L hl ↦ ?_)
  refine (compare _ (NativeCube.representative k _) (exponent k) L
    hr.moment hr.positive hr.sample hr.count ha hl).trans_eq ?_
  rw [mul_add,scale_cancel]

theorem threshold {δ : ℝ} (hk : ScaleOK) (hr : readyAt) (ha : available k + reserve k ≤ N)
    (hx : extra) (d : offer) (hj : ∀ X, Bracket (available k) δ (row k d X)) :
    |term k hk (family k d)| ≤ ((Half + Half) + (Half + Half)) + δ := by
  let D := family k d
  have h (X) : Bracket (available k) δ (pay k D X) := by
    rw [show D = family k d from rfl,row_pay]
    exact (hj X).shift _
  have ht := term_error k hk hr hx D
  have hu : |WalshBand.average k hk D (contrast low)| ≤ (Half + Half) + δ := by
    have hz : WalshBand.average k hk D (fun _ ↦ 0) = 0 := by
      simp only [WalshBand.average,expectation_const,Finset.expect_const Finset.univ_nonempty]
    conv_lhs => rw [← sub_zero (WalshBand.average _ _ _ _),← hz]
    refine pointwise k hk D _ _ fun c x e ↦ ?_
    rw [sub_zero]
    exact finite k hr ha _ (fun _ _ ↦ h _)
  rw [abs_sub_comm] at ht
  rw [add_assoc (Half + Half)]
  have h₁ := abs_sub_le (term k hk D) (WalshBand.average k hk D (contrast low)) 0
  rw [sub_zero,sub_zero] at h₁
  exact h₁.trans (add_le_add ht hu)

end

end

/-! ## Security of the complete stored view for adaptive observers -/

section

open Filter
open WalshBand (contrast term term_error scale_cancel pointwise)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)

section

variable (k : ℕ)

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (δ : ℕ → ℝ) (he : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, ∀ X, Bracket (available i) (δ i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  have hn := DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add hn hn
  refine (WalshBand.observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add ht ht) he))
  filter_upwards [h,ready,smaller,vanishing 1,WalshBand.eventually_extra] with i hi hr hk ha hx
  rw [WalshBand.contribution,dite_eq_left hk]
  have hu : available i + reserve i ≤ dimension i := by unfold available; omega
  exact ENNReal.ofReal_le_ofReal (threshold i hk hr hu hx _ hi)

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Tree (available i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine security hl P d hd (fun _ ↦ 0) ?_ (h.mono fun i hi X ↦ (hi X).bracket)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem Tree.mono {n b a : ℕ} {f : Bits n → ℝ} (h : Tree b f) (ha : b ≤ a) : Tree a f := by
  induction h generalizing a with
  | last hl hm hf he => exact .last hl (hm.trans ha) hf he
  | next hl hv hb hf _ => exact .next hl hv (hb.trans ha) hf
  | coin μ f _ ih => exact .coin μ f (fun i ↦ ih i ha)

def depth (i : ℕ) := available i / 2

theorem half (a : ℕ) :
    ∀ᶠ i in atTop, a * (dimension i - 2*depth i) ≤ dimension i := by
  filter_upwards [vanishing (2*a)] with i hi
  have hp : 0 < reserve i := by unfold reserve; positivity
  have h : dimension i - 2*depth i ≤ 2*reserve i := by unfold depth available; omega
  refine (Nat.mul_le_mul_left a h).trans ?_
  rw [← mul_assoc,mul_comm a 2]
  exact hi

/-- Up to (n - o(n))/2 fully adaptive parity queries, chosen separately
at each normalized view. Only the stored observer requires a circuit bound. -/
theorem parities (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ X, NativeBias.ParityTree (depth i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine original hl P d hd ?_
  filter_upwards [h] with i hi
  exact fun X ↦ (adaptive (hi X)).mono (by unfold depth; omega)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshTree
