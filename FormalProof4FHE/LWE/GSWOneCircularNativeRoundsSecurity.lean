import FormalProof4FHE.LWE.GSWOneCircularNativeRoundsBudget

/-! # A single observation reduces to the remaining rounds -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)
local notation "Q" => StoredParity.signal (native k) pub

variable {J : Type} [Fintype J]

/-- Uniformity over families allows a fresh choice of the next set of
columns for every possible observation of the previous columns. -/
def Bound (r m : ℕ) (η : ℝ) :=
  ∀ (I : Type) [Fintype I] (b : I → ℕ), Fits k b →
    ∀ (a : Ks → I) (d : I → ViewObserver k), (∀ j, Mixture S (d j) m) →
    (∀ j, Rounds k r (b j) (d j)) →
      (𝔼 s, difference k (d (a s)) s s) ≤ η

theorem next_bound {m r : ℕ} {η : ℝ} (hk : atRoot k ≤ k) (ih : Bound k r m η)
    (c : J → Stage k) (t : J → ℕ) (ht : Fits k (fun z : Paths k c ↦ t z.1))
    (a : Ks → J) (d : J → ViewObserver k) (hd : ∀ j, Mixture S (d j) m)
    (hc : ∀ j y, Rounds k r (t j) (rest k (c j) (d j) y)) :
    (𝔼 s, decision k (rest k (c (a s)) (d (a s))) s
      (compressedView k hk s (base k (c (a s)) s))) ≤ η := by
  refine (Finset.expect_le_expect fun s _ ↦ draw_decision k hk _ s _).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (draw k hk) η]
  apply supported
  intro F hF
  obtain ⟨l,X,he⟩ := draw_short k hk F hF
  let index := fun s ↦ (⟨a s,(c (a s)).tag s,l s⟩ : Paths k c)
  let display := fun z : Paths k c ↦
    save (X z.2.2 + (-(c z.1).coeff z.2.1,(c z.1).offset z.2.1))
  let D := fun z : Paths k c ↦ rest k (c z.1) (d z.1) (display z)
  simp only [he]
  exact ih _ _ ht index D
    (fun z ↦ (combined_small k _ _ (hd z.1)).1 _)
    (fun z ↦ hc z.1 _)

theorem decision_bound {m r : ℕ} {η ε : ℝ} (hk : atRoot k ≤ k)
    (hu : Transfer k hk m ε) (ih : Bound k r m η)
    (c : J → Stage k) (t : J → ℕ) (ht : Fits k (fun z : Paths k c ↦ t z.1))
    (a : Ks → J) (d : J → ViewObserver k) (hd : ∀ j, Mixture S (d j) m)
    (hc : ∀ j y, Rounds k r (t j) (rest k (c j) (d j) y)) :
    (𝔼 s, |pending k (c (a s)) (d (a s)) s s -
      pending k (c (a s)) (d (a s)) s (blank k)|) ≤ ε + ε + η := by
  let z := fun s ↦ base k (c (a s)) s
  let D := fun s ↦ rest k (c (a s)) (d (a s))
  have hD (s u : Ks) : Mixture S (second k (D s) s u) m :=
    (combined_small k _ _ (hd (a s))).2 _ _
  have hs := hu z (fun s ↦ second k (D s) s s) (fun s ↦ hD s s)
  have hz := hu z (fun s ↦ second k (D s) s (blank k)) (fun s ↦ hD s _)
  refine le_trans ?_ (add_le_add (add_le_add hs hz) (next_bound k hk ih c t ht a d hd hc))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ four_terms _ _ _ _

theorem step_error (c : Stage k) (d : ViewObserver k) (hc : Valid k c d) (s : Ks) :
    difference k d s s ≤ penalty k +
      |pending k c d s (blank k) - observe k d s (blank k)| +
      |pending k c d s s - pending k c d s (blank k)| := by
  rw [pending_self]
  have h := abs_sub_le (observe k d s s)
    (observeBody k d s (NativeAux.mix k c.later (Q s) (phase k c s))) (observe k d s (blank k))
  exact h.trans ((add_le_add (hc s)
    (abs_sub_le _ (pending k c d s (blank k)) _)).trans (by rw [add_comm
      |observeBody k d s _ - pending k c d s (blank k)|,← add_assoc]))

theorem step_bound {m r : ℕ} {η ε δ : ℝ} (hk : atRoot k ≤ k)
    (hu : Transfer k hk m ε) (hm : Comparison k m δ) (ih : Bound k r m η) :
    Bound k (r+1) m (penalty k + δ + (ε + ε + η)) := by
  intro I _ b hb a d hd hr
  simp only [Rounds] at hr
  choose c t hp ht hv hc using hr
  have hz := blank_bound k hm c (tag_budget k c b t hb ht hp) a d hd
  have hs := decision_bound k hk hu ih c t (append_budget k c b t hb ht) a d hd hc
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hz) hs)
  conv_rhs => lhs; lhs; rw [← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ step_error k _ _ (hv (a s)) s

/-! ## A linear loss for any admissible number of adaptive rounds -/

theorem depth_charge {r b : ℕ} {d : ViewObserver k} (h : Rounds k r b d) :
    2^r ≤ b := by
  induction r generalizing b d with
  | zero =>
    change Leaf k b d at h
    obtain ⟨L,_,hc,a,_⟩ := h
    rw [pow_zero]
    exact (Fintype.card_pos_iff.mpr ⟨a (blank k)⟩).trans_le hc
  | succ r ih =>
    rw [Rounds] at h
    obtain ⟨c,t,_,hc,_,hr⟩ := h
    have h1 : 0 < charge k c := Fintype.card_pos_iff.mpr ⟨c.tag (blank k)⟩
    have h2 : 2 ≤ 2^bits k := by
      have hb : 1 ≤ bits k := by change 0 < bits k; unfold NativeAux.bits width scale; rw [dim_formula]; positivity
      exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hb)
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul (h2.trans (Nat.le_mul_of_pos_left _ h1))
      (ih (hr (save 0)))) hc

theorem finite_bound {m : ℕ} {ε δ : ℝ} (hk : atRoot k ≤ k)
    (hu : Transfer k hk m ε) (hm : Comparison k m δ) (r : ℕ) :
    Bound k r m (penalty k + δ + (r : ℝ) * (penalty k + δ + (ε + ε))) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    intro I _ b hb a d hd hr
    exact leaf_bound k hm b hb a d hd hr
  | succ r ih =>
    convert step_bound k hk hu hm ih using 1
    push_cast
    ring

theorem total_bound {m : ℕ} {ε δ : ℝ} (hk : atRoot k ≤ k)
    (hu : Transfer k hk m ε) (hm : Comparison k m δ)
    (d : ViewObserver k) (hd : Mixture S d m) (r b : ℕ) (hb : 2 * b ≤ NativeHints.budget k)
    (h : Rounds k r b d) :
    actualGap k d ≤ penalty k + δ + (r : ℝ) * (penalty k + δ + (ε + ε)) := by
  exact finite_bound k hk hu hm r Unit (fun _ ↦ b) (by simpa [Fits] using hb)
    (fun _ ↦ ()) (fun _ ↦ d) (fun _ ↦ hd) (fun _ ↦ h)

def Admissible (d : ViewObserver k) :=
  ∃ r b, 2 * b ≤ NativeHints.budget k ∧ Rounds k r b d

theorem depth_le {r b : ℕ} {d : ViewObserver k} (hb : 2 * b ≤ NativeHints.budget k)
    (h : Rounds k r b d) : r ≤ N := by
  have ht := (depth_charge k h).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hb)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht).trans (Nat.sub_le _ _)

theorem rounds_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Admissible i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hm⟩ := affine_messages hl P
  have h0 := negligible_ofReal_add penalty_small hδ
  have h1 := negligible_ofReal_add h0 (negligible_ofReal_add he he)
  let B : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_eventuallyLE ?_ (negligible_add h0 (negligible_polynomial_mul h1 B))
  filter_upwards [smaller,hu,hm,h] with i hi ht ha ho
  obtain ⟨r,b,hb,hr⟩ := ho
  have hv := (actual_le i (d i)).trans (total_bound i hi (ht hi) ha _ (hd i) r b hb hr)
  refine (ENNReal.ofReal_le_ofReal hv).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hx : B.eval i = dimension i := by rw [dim_formula]; simp [B]
  rw [hx]
  exact_mod_cast depth_le i hb hr

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
