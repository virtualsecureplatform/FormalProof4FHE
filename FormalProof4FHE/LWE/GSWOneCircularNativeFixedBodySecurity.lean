import FormalProof4FHE.LWE.GSWOneCircularNativeFixedBodyResponse

/-! # Security from a bound on the average number of response functions -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFixedBody
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (translate_body observeBody response)
open NativeDense (encode label_eq)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack)

/-! ## Uniform security for all fixed response vectors -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "V" s:arg => model k ι T s

noncomputable def bias (p : Fin N) (f : ViewObserver k) (s : Ks) (b x : Body) :=
  |fixed k p f s (V s) b x - uniform k f x|

theorem nn (p : Fin N) (f : ViewObserver k) (s : Ks) (b x : Body) :
    0 ≤ bias k ι T p f s b x := abs_nonneg _

theorem mean_bound (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i) (U : Finset (Fin (dimension i))), (∀ p, e p ∈ U) →
        ∀ f : ViewObserver i, Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          ∀ (p : Fin (dimension i)) (b x : Correction.Affine.Body i),
            (𝔼 s, bias i e U p f s b x) ≤ ε i := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2 * (2 + Real.exp 17))
  obtain ⟨ε,hε,ht⟩ := NativeLift.stored_at cubic fits hl (budget P) (Polynomial.C c)
  refine ⟨fun i ↦ max (ε i) 0,fun _ ↦ le_max_right _ _,?_,?_⟩
  · refine negligible_of_le ?_ hε
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  filter_upwards [ht,eventually_ge_atTop (22464*22464)] with i hi hk
  intro e U hU f hf p b x
  obtain ⟨A,v,h⟩ := NativeCarry.model_affine i e U (by omega) hU
  have hp : (𝔼 l, NativeShort.price (fun u ↦ encode e (l,u)) (cubic (atRoot i))) ≤
      (Polynomial.C c).eval i := by
    simp only [NativeDense.mean,Finset.expect_const Finset.univ_nonempty,Polynomial.eval_C]
    exact (NativeTop.mean_bound i (Nat.le_sqrt.mpr hk)).trans hc
  have hb := hi _ _ (fun l a ↦ encode e (l,a)) hp (fun l ↦ (-A l,v l))
    (fun _ ↦ test i p b x f) (fun _ ↦ gates i P f hf p b x)
  let F := fun s ↦ bias i e U p f s b x
  change (𝔼 s, F s) ≤ _
  rw [← Fintype.expect_equiv (encode e) (fun q ↦ F (encode e q)) F (fun _ ↦ rfl),NativePad.avg_prod]
  refine le_trans ?_ (hb.trans (le_max_left _ _))
  refine Finset.expect_le_expect fun l _ ↦ Finset.expect_le_expect fun a _ ↦ ?_
  unfold F bias fixed
  rw [h,label_eq,translate_body,ideal_eq]

end

/-! ## Comparing tables with a short list of possible response functions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "delta" s:arg => shift k T (turn ι s)

local notation "V" s:arg => model k ι T s
local notation "ListB" => Correction.Affine.Body k → Finset (Correction.Affine.Body k)

def Covers (f : ViewObserver k) (L : ListB) :=
  ∀ s : Ks, ∀ b : Body, ∃ x ∈ L b, ∀ A, response k f A (b + delta s) = response k f A x

theorem congr_bias (p : Fin N) (f : ViewObserver k) (s : Ks) (b x y : Body)
    (h : ∀ A, response k f A x = response k f A y) :
    bias k ι T p f s b x = bias k ι T p f s b y := by
  simp only [bias,fixed_eq,uniform,h]

noncomputable def amount (f : ViewObserver k) (L : ListB) (s : Ks) (p : Fin N) :=
  𝔼 b, (bias k ι T p f s b b + ∑ x ∈ L b, bias k ι T p f s b x)

theorem amount_nn (f : ViewObserver k) (L : ListB) (s : Ks) (p : Fin N) :
    0 ≤ amount k ι T f L s p :=
  Finset.expect_nonneg fun _ _ ↦ add_nonneg (nn _ _ _ _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ nn _ _ _ _ _ _ _ _)

theorem via_pivot (f : ViewObserver k) (L : ListB) (hL : Covers k ι T f L)
    (s : Ks) (p : Fin N) (hp : s p = true) :
    |observeBody k f s (V s + delta s) - observeBody k f s (V s)| ≤ amount k ι T f L s p := by
  let F := fixed k p f s (V s)
  let z := delta s
  have ht : observeBody k f s (V s) = 𝔼 b, F b b := by
    simpa only [add_zero] using conditioned k p s hp (V s) 0 f
  rw [ht,conditioned k p s hp]
  change |(𝔼 b, F b (b+z)) - 𝔼 b, F b b| ≤ _
  have he : (𝔼 b, F b (b+z)) - 𝔼 b, F b b =
      𝔼 b, ((F b (b+z) - uniform k f (b+z)) - (F b b - uniform k f b)) := by
    simp only [Finset.expect_sub_distrib,uniform_move]
    abel
  rw [he]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  refine (abs_sub _ _).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl ?_
  change bias k ι T p f s b (b+z) ≤ _
  obtain ⟨x,hx,h⟩ := hL s b
  rw [congr_bias k ι T p f s b (b+z) x h]
  exact Finset.single_le_sum (f := bias k ι T p f s b) (fun _ _ ↦ nn _ _ _ _ _ _ _ _) hx

theorem via_list (f : ViewObserver k) (L : ListB) (hL : Covers k ι T f L) :
    NativeCarry.gap k ι T f ≤ 𝔼 s, ∑ p, amount k ι T f L s p := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  by_cases hs : ∃ p, s p = true
  · obtain ⟨p,hp⟩ := hs
    exact (via_pivot k ι T f L hL s p hp).trans
      (Finset.single_le_sum (f := amount k ι T f L s)
        (fun j _ ↦ amount_nn k ι T f L s j) (Finset.mem_univ p))
  rw [NativeRedact.blank k ι T s hs,add_zero,sub_self,abs_zero]
  exact Finset.sum_nonneg fun p _ ↦ amount_nn k ι T f L s p

end

/-! ## A sufficient condition on the mean number of candidates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "ListB" => Correction.Affine.Body k → Finset (Correction.Affine.Body k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def volume (L : ListB) := 𝔼 b, ((L b).card:ℝ)

theorem cost (f : ViewObserver k) (L : ListB) (p : Fin N) {ε : ℝ}
    (h : ∀ b x, (𝔼 s, bias k ι T p f s b x) ≤ ε) :
    (𝔼 s, amount k ι T f L s p) ≤ (1 + volume k L)*ε := by
  unfold amount volume
  rw [Finset.expect_comm,add_mul,Finset.expect_mul]
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Body) Finset.univ_nonempty (1*ε)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm,one_mul]
  refine add_le_add (h b b) ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := L b) fun x _ ↦ h b x)

theorem finite (f : ViewObserver k) (L : ListB) (hL : Covers k ι T f L) {ε : ℝ}
    (h : ∀ p b x, (𝔼 s, bias k ι T p f s b x) ≤ ε) :
    NativeCarry.gap k ι T f ≤ N * (1 + volume k L)*ε := by
  refine (via_list k ι T f L hL).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun p _ ↦ cost k ι T f L p (h p))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,le_refl]

def Short (f : ViewObserver k) (r : ℕ) :=
  ∃ (e : Place k) (U : Finset (Fin N)) (L : ListB), (∀ p, e p ∈ U) ∧
    Covers k e U f L ∧ volume k L ≤ r

theorem family (hl : Hard cubic) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, Short i (f i) (J.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,h₀,hε,ht⟩ := mean_bound hl P
  obtain ⟨η,hη,hu⟩ := NativeCarry.negligible_distance hl P
  have hs : negligible (fun i ↦ ENNReal.ofReal
      ((dimension i:ℝ)*(1+J.eval i)*ε i)) := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
      size_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using scaled (size*(1+J)) hε
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small hη) hs)
  filter_upwards [h,ht,hu] with i hi hv hw
  obtain ⟨e,U,L,hU,hL,hb⟩ := hi
  have h₁ := finite i e U (f i) L hL (hv _ _ hU _ (hf i))
  have h₂ : (dimension i:ℝ)*(1+volume i L)*ε i ≤ dimension i*(1+((J.eval i:ℕ):ℝ))*ε i := by
    have := h₀ i
    gcongr
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (NativeCarry.bound i e U (f i))).2,hw _ _ hU _ (hf i),h₁,h₂]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeFixedBody
