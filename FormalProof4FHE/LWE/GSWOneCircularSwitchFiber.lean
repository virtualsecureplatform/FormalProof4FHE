import FormalProof4FHE.LWE.GSWOneCircularSwitchInner

/-! # Choosing a translation after conditioning on the exterior bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner.Fiber
open GSWQuadraticPreimageGSW GSWGadget Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle TFHE.NoiseBounds

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n) {r : ℕ} (u : Fin r ⊕ Fin (d-r) ≃ Fin d)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "SmallBatch" => BatchTranscript (ZMod q) r M
local notation "Out" => Masks q (d-r) M

theorem factor {α β γ : Type} [Nonempty α] {l : ℕ}
    (f : α → β) (tag : α → γ) [Fintype γ] (hl : Fintype.card γ ≤ l)
    (hf : ∀ x y, tag x = tag y → f x = f y) :
    ∃ (T : Fin l → β) (pick : α → Fin l), ∀ x, f x = T (pick x) := by
  classical
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card γ ≤ Fintype.card (Fin l) by simpa using hl)
  let p := fun x ↦ enc (tag x)
  refine ⟨fun i ↦ f (Function.invFun p i),p,fun x ↦ hf _ _ (enc.injective ?_)⟩
  change p x = p (Function.invFun p (p x))
  exact (Function.invFun_eq (f := p) ⟨x,rfl⟩).symm

theorem condition {ε : ℝ} {l : ℕ}
    (hc : ∀ (z : Raw) (V : Fin l → SmallBatch) (pick : Bits r → Fin l),
      (𝔼 s, |sensitivity g p D (nest e u) χ z (V (pick s)) s|) ≤ ε)
    (a : Raw) (T : Bits d → Half)
    (ht : ∀ b, ∃ (V : Fin l → Half) (pick : Bits r → Fin l),
      ∀ s, T (join u Bool (s,b)) = V (pick s)) :
    (𝔼 x, |sensitivity g p D e χ a (T x) x|) ≤ ε := by
  let F := fun x ↦ |sensitivity g p D e χ a (T x) x|
  change (𝔼 x, F x) ≤ ε
  rw [← Fintype.expect_equiv (join u Bool) (fun x ↦ F (join u Bool x)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  obtain ⟨V,pick,hv⟩ := ht b
  simp only [F,hv,change_eq g p e u]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
    hc _ (fun i ↦ shift g p u b (V i)) pick

def suffix {w : ℕ} (hw : w ≤ r) (s : Bits r) : Bits (r-w) :=
  fun i ↦ s ⟨w + i.val,by omega⟩

theorem agree {w : ℕ} (hw : w ≤ r) (hr : r ≤ d) (x y : Bits r)
    (he : suffix hw x = suffix hw y) (b : Bits (d-r)) (i : Fin d) (hi : w ≤ i.val) :
    join (Prefix.splitAt hr) Bool (x,b) i = join (Prefix.splitAt hr) Bool (y,b) i := by
  obtain ⟨z,rfl⟩ := (Prefix.splitAt hr).surjective i
  cases z with
  | inr t => simp [join]
  | inl t =>
    change w ≤ t.val at hi
    have ht := congrFun he (⟨t.val-w,by omega⟩ : Fin (r-w))
    simp [suffix,Nat.add_sub_of_le hi] at ht
    simp [join,ht]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} {P : Polynomial ℕ}

variable {w : ℕ → ℕ} (hr : ∀ k, r k ≤ cubic k) (hw : ∀ k, w k ≤ r k)
  (N : Polynomial ℕ) (hs : ∀ᶠ k in Filter.atTop, 2^(r k - w k) ≤ N.eval k)

theorem stars (hl : Hard r) (D : ∀ k, ViewObserver k) (hd : Small D P)
    {h : ℕ → ℕ} (hh : Slack h)
    (hdim : ∀ k, w k ≤ cubic k)
    (hb : ∀ᶠ k in Filter.atTop, w k ≤ r k ∧ r k ≤ cubic k ∧ 2^(r k - w k) ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (source (mixed k (h k) (tailSet hdim k)) (narrow k)))) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P N hl
  have hn := negligible_ofReal_add (negligible_error hh) hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1,hb] with k hk ht hu
  obtain ⟨Z,pick,hz,hpick⟩ := local_fit k (h k) _ (tailSet hdim k) hk le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : 0 ≤ measured k (D k) (source (mixed k (h k) (tailSet hdim k)) (narrow k)) := abs_nonneg _
  refine (le_mul_of_one_le_left hn' hp).trans ?_
  apply bound _ _ _ _ _ _ _ Z pick _ _ hm (distance hk ht hz)
  intro x u
  refine condition _ _ _ (Prefix.splitAt hu.2.1) _ _ (l := N.eval k) ?_ x (fun s ↦ u (pick s)) ?_
  · intro a t v
    exact hc k _ (hd k) _ (fun _ ↦ a) t v
  intro b
  refine factor _ (suffix hu.1) ?_ ?_
  · simpa [Bits,Fintype.card_fun] using hu.2.2
  intro s t he
  refine congrArg u (hpick _ _ fun i hi ↦ ?_)
  exact agree hu.1 hu.2.1 s t he b i ((tail_mem hdim k i).mp hi)

include hr hw hs in
theorem prefix_iff (hl : Hard r) (D : ∀ k, ViewObserver k) (hd : Small D P)
    {h : ℕ → ℕ} (hh : Slack h) :
    let ht := fun k ↦ (hw k).trans (hr k)
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |∑ i : Triangle.Index (w k), step k (h k) (tailSet ht k) (D k) (edge ht k i)|) := by
  intro ht
  rw [challenge_iff hl (Filter.Eventually.of_forall hr) D hd]
  have hmix := stars N hl D hd hh ht (hs.mono fun k hk ↦ ⟨hw k,hr k,hk⟩)
  have hb := negligible_ofReal_add (compression D) hmix
  have he (i : ℕ) :
      |challenge i (D i) - (|∑ c : Triangle.Index (w i),
        step i (h i) (tailSet ht i) (D i) (edge ht i c)|)| ≤
        |target i (D i) - challenge i (D i)| +
          measured i (D i) (source (mixed i (h i) (tailSet ht i)) (narrow i)) := by
    rw [← prefix_sum ht]
    refine (abs_sub_le _ (target i (D i)) _).trans ?_
    rw [abs_sub_comm (challenge i (D i))]
    exact add_le_add le_rfl (Menu.approximation _ _ _ _)
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans
      ((abs_sub_comm _ _).le.trans (he i)))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (he i))

def reduced (r : ℕ → ℕ) (k : ℕ) := r k - Nat.log 2 (k+1)

theorem fits (r : ℕ → ℕ) (k : ℕ) : reduced r k ≤ r k := Nat.sub_le _ _

theorem budget (r : ℕ → ℕ) (k : ℕ) :
    2^(r k - reduced r k) ≤ (Polynomial.X + 1 : Polynomial ℕ).eval k := by
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  refine le_trans ?_ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))
  exact Nat.pow_le_pow_right (by decide) (by unfold reduced; omega)

include hr in
theorem reduced_iff (hl : Hard r) (D : ∀ k, ViewObserver k) (hd : Small D P) :
    let ht := fun k ↦ (fits r k).trans (hr k)
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |∑ i : Triangle.Index (reduced r k),
        step k (reserve k) (tailSet ht k) (D k) (edge ht k i)|) :=
  prefix_iff hr (fits r) _ (Filter.Eventually.of_forall (budget r)) hl D hd reserve_slack

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner.Fiber
