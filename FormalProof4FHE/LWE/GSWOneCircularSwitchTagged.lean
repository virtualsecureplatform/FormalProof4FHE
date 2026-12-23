import FormalProof4FHE.LWE.GSWOneCircularSwitchHadamard

/-! # A common affine table for several translates of a Hadamard code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball

variable {n h q d m : ℕ} [NeZero q]

structure Family (n h m : ℕ) extends Labels n h where
  tag : Fin m → Bits n
  slot : Fin m → Bits h → Fin n
  same : ∀ i a, label (slot i a) = a
  fixed : ∀ i a, tag i (pos a) = false
  mark : ∀ i j a, tag i (slot j a) = decide (i = j)

variable (C : Family n h m)

theorem exists_family (hn : (m+1)*2^h ≤ n) : Nonempty (Family n h m) := by
  have hi : Fintype.card (Option (Fin m) × Bits h) ≤ Fintype.card (Fin n) := by
    simpa [Bits,Fintype.card_fun] using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hi
  let dec := Function.invFun f
  have he (u) : dec (f u) = u := Function.leftInverse_invFun f.injective _
  exact ⟨{ label := fun i ↦ (dec i).2
           pos := fun a ↦ f (none,a)
           right := by simp [he]
           tag := fun i j ↦ decide (some i = (dec j).1)
           slot := fun i a ↦ f (some i,a)
           same := by simp [he]
           fixed := by simp [he]
           mark := by simp [he] }⟩

def offsetAt (i : Fin m) (u : Bits h) :=
  Parity.combine (word C.toLabels u) (C.tag i)

theorem fixed_sign (i : Fin m) (u a : Bits h) :
    Parity.bitSign (offsetAt C i u (C.pos a)) = Parity.walsh a u := by
  simp only [offsetAt,Parity.combine,C.fixed,Bool.xor_false,sign,C.right]

theorem slot_sign (i j : Fin m) (u a : Bits h) :
    Parity.bitSign (offsetAt C i u (C.slot j a)) =
      if i = j then -Parity.walsh a u else Parity.walsh a u := by
  have he := sign C.toLabels (C.slot j a) u
  rw [C.same] at he
  rw [← he]
  by_cases hi : i = j <;> simp only [offsetAt,Parity.combine,C.mark,hi,decide_true,
    decide_false,Bool.xor_true,Bool.xor_false,↓reduceIte]
  all_goals cases word C.toLabels u (C.slot j a) <;> simp [Parity.bitSign]

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Body" => Fin M → ZMod q

def basis (s : Bits n) (k : Fin n) (v : Body) : Raw :=
  (Matrix.of fun l j ↦ if l = k then 2 * (Parity.bitSign (s k) : ZMod q) * v j else 0,
    fun j ↦ (Parity.bitSign (s k) : ZMod q) * v j)

omit [NeZero q] in
theorem read (s x : Bits n) (k : Fin n) (v : Body) (j : Fin M) :
    phase g p (basis g p s k v) (Parity.combine s x) j =
      (Parity.bitSign (x k) : ZMod q) * v j := by
  simpa [phase,basis,vecMul,dotProduct,binaryEmbed,Parity.combine]
    using bit (s k) (x k) (v j)

def data (s : Bits n) (i : Fin m) (a : Bits h) : Body :=
  fun j ↦ ∑ u, (Parity.walsh a u : ZMod q) *
    high (h := h+1) g p (Parity.combine s (offsetAt C i u)) j

def piece (s : Bits n) (i : Fin m) (a : Bits h) : Raw :=
  basis g p s (C.pos a) (data C g p s i a) -
  basis g p s (C.slot i a) (data C g p s i a)

def shared (s : Bits n) : Raw := ∑ i, ∑ a, piece C g p s i a

omit [NeZero q] in
theorem phase_linear (s : Bits n) (j : Fin M) :
    ∃ L : Raw →+ ZMod q, ∀ T, L T = phase g p T s j := by
  refine ⟨⟨⟨fun T ↦ phase g p T s j,by simp [phase]⟩,?_⟩,fun _ ↦ rfl⟩
  intro A B
  simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add,Pi.sub_apply,Pi.add_apply]
  abel

theorem evaluation (s : Bits n) (i : Fin m) (u : Bits h) (j : Fin M) :
    let r := Parity.combine s (offsetAt C i u)
    phase g p (shared C g p s) r j = (2:ZMod q)^(h+1) * high (h := h+1) g p r j := by
  intro r
  obtain ⟨L,hl⟩ := phase_linear g p r j
  rw [← hl,shared,map_sum,Finset.sum_eq_single i]
  · simp only [map_sum,piece,map_sub]
    simp only [hl,r,read,fixed_sign,slot_sign,ite_true,
      Int.cast_neg,neg_mul,sub_neg_eq_add,← two_mul,← Finset.mul_sum]
    rw [pow_succ',mul_assoc]
    congr 1
    simp only [data,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,orthogonal]
    simp
  · intro k _ hk
    simp only [map_sum,piece,map_sub]
    simp only [hl,r,read,fixed_sign,slot_sign,Ne.symm hk,↓reduceIte,
      sub_self,Finset.sum_const_zero]
  simp

theorem offset (s : Bits n) (i : Fin m) (u : Bits h) :
    let r := Parity.combine s (offsetAt C i u)
    phase g p (shared C g p s) r + low g p (h+1) r = -reset g p r := by
  intro r
  funext j
  simp only [Pi.add_apply,r,evaluation,high,low,Pi.neg_apply]
  rw [← Nat.cast_ofNat (R := ZMod q) (n := 2),← Nat.cast_pow,← Nat.cast_mul,
    ← Nat.cast_add,add_comm,Nat.mod_add_div,ZMod.natCast_zmod_val]

variable (R rounds : ℕ) (D : Observer g n p)
local notation "χ" => UniformInterval.sample q R rounds
theorem near (s : Bits n) (i : Fin m) (u : Bits h) :
    let r := Parity.combine s (offsetAt C i u)
    |response g p χ D r 0 - affine g p χ D (shared C g p s) r| ≤
      Reduction.loss M R rounds (2^(h+1)) := by
  intro r
  unfold affine response
  rw [sub_sub_sub_cancel_right,average,average,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [add_zero,show -reset g p r + (phase g p (shared C g p s) r + reset g p r) =
    phase g p (shared C g p s) r by abel,← show phase g p (shared C g p s) r +
      low g p (h+1) r = -reset g p r from offset C g p s i u,← add_assoc]
  exact noise g p R rounds D r A _

def oddCount (z : Bits n) := (Finset.univ.filter fun i ↦ Parity.walsh z (C.tag i) = -1).card

noncomputable def factor (z : Bits n) := 𝔼 i, (Parity.walsh z (C.tag i) : ℝ)

theorem factor_eq (z : Bits n) :
    factor C z = ((m:ℝ) - 2 * oddCount C z) / m := by
  unfold factor
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have he (i : Fin m) : (Parity.walsh z (C.tag i) : ℝ) =
      1 - 2 * (if Parity.walsh z (C.tag i) = -1 then 1 else 0) := by
    rcases Parity.unit z (C.tag i) with h|h <;> norm_num [h]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [oddCount]

open scoped Classical in
noncomputable def project (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :=
  ∑ z ∈ Finset.univ.filter (dual C.toLabels), factor C z * mode G ys t z

theorem projection (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :
    project C G ys t = 𝔼 i, 𝔼 u, Ball.Many.residual t (moved G (offsetAt C i u)) ys := by
  classical
  have he (i : Fin m) (u : Bits h) : Ball.Many.residual t (moved G (offsetAt C i u)) ys =
      ∑ z, (Parity.walsh z (offsetAt C i u) : ℝ) * mode G ys t z :=
    Finset.sum_congr rfl fun _ _ ↦ moved_mode _ _ _ _ _
  simp only [he,Finset.expect_sum_comm]
  simp only [offsetAt,product,Int.cast_mul,← Finset.expect_mul,cancel]
  simp only [project,Finset.sum_filter,ite_mul,one_mul,zero_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : dual C.toLabels z <;> simp [hz,factor]

open scoped Classical in
theorem support_sum (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :
    project C G ys t =
      ∑ z ∈ Finset.univ.filter (fun z ↦ dual C.toLabels z ∧ 2 * oddCount C z ≠ m ∧
        ∀ y ∈ ys, reach t < (diffSet y z).card), factor C z * mode G ys t z := by
  symm
  apply Finset.sum_subset
  · exact fun _ hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.1⟩
  intro z hz hn
  by_cases hh : 2 * oddCount C z = m
  · have he : 2 * (oddCount C z:ℝ) = m := by exact_mod_cast hh
    rw [factor_eq,he,sub_self,zero_div,zero_mul]
  have he : ¬ ∀ y ∈ ys, reach t < (diffSet y z).card :=
    fun hy ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2,hh,hy⟩)
  push Not at he
  rw [mode,Ball.Many.outside _ _ _ he,mul_zero]

theorem distinct : Function.Injective (fun p : Fin m × Bits h ↦ offsetAt C p.1 p.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change offsetAt C i u = offsetAt C j v at he
  have h (x : Bits h) (t : Fin m) :
      offsetAt C t x (C.slot i Parity.emptyBits) = decide (t = i) := by
    simp [offsetAt,word,Parity.combine,C.same,C.mark,Parity.emptyBits,Parity.walsh,
      Parity.bitSign]
  have hi := congrFun he (C.slot i Parity.emptyBits)
  rw [h,h] at hi
  have hij : j = i := by simpa using hi.symm
  subst j
  have hw : word C.toLabels u = word C.toLabels v := by
    funext a
    simpa [offsetAt,Parity.combine] using congrFun he a
  have hz : Parity.combine u v = Parity.emptyBits := by
    rw [← word_zero C.toLabels,linear,hw]
    funext a
    simp [Parity.combine,Parity.emptyBits]
  have huv : u = v := by
    funext a
    simpa [Parity.combine,Parity.emptyBits] using congrFun hz a
  rw [huv]

open scoped Classical in
noncomputable def multiplier (z : Bits n) := if dual C.toLabels z then factor C z else 0

theorem mean_sign (z : Bits n) :
    multiplier C z = 𝔼 p : Fin m × Bits h, (Parity.walsh z (offsetAt C p.1 p.2) : ℝ) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [offsetAt,product,Int.cast_mul,← Finset.expect_mul,cancel]
  by_cases he : dual C.toLabels z <;> simp [multiplier,factor,he]

variable [NeZero m]

theorem energy :
    (𝔼 z, (multiplier C z)^2) = ((m:ℝ) * 2^h)⁻¹ := by
  let f := fun (p : Fin m × Bits h) z ↦ (Parity.walsh z (offsetAt C p.1 p.2) : ℝ)
  have hh (p r : Fin m × Bits h) : (𝔼 z, f p z * f r z) = if p = r then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold f
    rw [SearchFiber.orthogonal]
    have he : offsetAt C p.1 p.2 = offsetAt C r.1 r.2 ↔ p = r := (distinct C).eq_iff
    simp only [he]
    split <;> simp
  have hs (z : Bits n) : multiplier C z ^ 2 = 𝔼 p, 𝔼 r, f p z * f r z := by
    rw [sq,mean_sign,Finset.expect_mul]
    exact Finset.expect_congr rfl fun p _ ↦ Finset.mul_expect _ _ _
  simp only [hs]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun p _ ↦ ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  rw [Finset.expect_comm]
  simp only [hh,Fintype.expect_eq_sum_div_card]
  simp [Bits]


noncomputable def model (s : Bits n) := moved (affine g p χ D (shared C g p s)) s

omit [NeZero m] in
theorem model_value (s : Bits n) (i : Fin m) (u : Bits h) :
    moved (model C g p R rounds D s) (offsetAt C i u) Parity.emptyBits =
      affine g p χ D (shared C g p s) (Parity.combine s (offsetAt C i u)) := by
  have he : Parity.combine (offsetAt C i u) Parity.emptyBits = offsetAt C i u := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  rw [moved,he,model,moved]

local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

theorem local_bound {t : ℕ} (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (s : Bits n) (ys : List (Bits n)) :
    |(𝔼 i, 𝔼 u, response g p χ D (Parity.combine s (offsetAt C i u)) 0) -
      project C (model C g p R rounds D s) ys t| ≤
      Reduction.loss M R rounds (2^(h+1)) + error t d ys.length b := by
  have hs : smallOn d b (model C g p R rounds D s) := by
    apply Flux.shift
    intro e c
    simp_rw [Edges.restrict]
    exact exterior_bound g p χ D _ (hc e) _ _
  rw [projection,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  refine (abs_sub_le _ (moved (model C g p R rounds D s) (offsetAt C i u) Parity.emptyBits) _).trans
    (add_le_add ?_ (Ball.Many.reduction ht hn hb _ ?_ (Flux.shift hs _) ys))
  · rw [model_value]
    exact near C g p R rounds D s i u
  intro x
  have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold moved model moved affine response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

theorem average_word (Z : Bits n → ℝ) :
    (𝔼 s, 𝔼 i, 𝔼 u, Z (Parity.combine s (offsetAt C i u))) = 𝔼 s, Z s := by
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun i _ ↦ ?_).trans
    (Finset.expect_const Finset.univ_nonempty _)
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun u _ ↦ ?_).trans
    (Finset.expect_const Finset.univ_nonempty _)
  refine Fintype.expect_equiv (Parity.flipBy (offsetAt C i u)) _ _ fun s ↦ ?_
  exact congrArg Z (by funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm])

noncomputable def reduced (t : ℕ) (Y : Bits n → List (Bits n)) :=
  |𝔼 s, project C (model C g p R rounds D s) (Y s) t|

theorem reduction {t : ℕ} (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (Y : Bits n → List (Bits n)) {l : ℕ} (hm : ∀ s, (Y s).length ≤ l) :
    |advantage g n p χ D - reduced C g p R rounds D t Y| ≤
      Reduction.loss M R rounds (2^(h+1)) + (1 + (t:ℝ)^8)^l * (b + (1/2)^d) := by
  rw [genuine_gap,← average_word C (fun s ↦ response g p χ D s 0),reduced]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  refine (local_bound C g p R rounds D ht hn hb hc s (Y s)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
    (pow_le_pow_right₀ (by simp) (hm s))) (by positivity)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (Y : ∀ k, Bits (dimension k) → List (Bits (dimension k)))
  {H : ℕ → ℕ} {J : ℕ → ℕ} [∀ k, NeZero (J k)]
  (L : ∀ k, Family (dimension k) (H k) (J k))

def groups (k : ℕ) := if k = 0 then 1 else 2 * ((k+1)^2 - 1)

instance (k : ℕ) : NeZero (groups k) := by
  have he : k+1 ≤ (k+1)^2 := Nat.le_self_pow (by decide) _
  constructor
  unfold groups
  split <;> omega

def depth (k : ℕ) := Nat.log 2 (cubic k)

theorem capacity (k : ℕ) : (groups k + 1) * 2^depth k ≤ dimension k := by
  have he : dimension k = (2 * (k+1)^2) * cubic k := by
    rw [← Flip.Original.size_eq]
    simp only [Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,cubic]
    ring
  rw [he]
  refine Nat.mul_le_mul ?_ (Nat.pow_log_le_self 2 (by unfold cubic; positivity))
  have hp : 0 < (k+1)^2 := by positivity
  unfold groups
  split <;> omega

noncomputable def layout (k : ℕ) : Family (dimension k) (depth k) (groups k) :=
  Classical.choice (exists_family (capacity k))

theorem coverage (k : ℕ) (hk : 1 ≤ k) :
    dimension k < 3 * (groups k * 2^depth k) := by
  have he : dimension k = (2 * (k+1)^2) * cubic k := by
    rw [← Flip.Original.size_eq]
    simp only [Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,cubic]
    ring
  have hl : cubic k < 2^depth k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hp : 4 ≤ (k+1)^2 := by nlinarith
  have hm : 4 * (k+1)^2 ≤ 3 * groups k := by unfold groups; split <;> omega
  calc
    _ = _ := he
    _ < (2 * (k+1)^2) * (2^depth k * 2) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
    _ = 4 * (k+1)^2 * 2^depth k := by ring
    _ ≤ _ := by rw [← Nat.mul_assoc 3]; exact Nat.mul_le_mul_right _ hm

theorem native_energy (k : ℕ) (hk : 1 ≤ k) :
    (𝔼 z, (multiplier (layout k) z)^2) < 3 / dimension k := by
  rw [energy,inv_eq_one_div]
  have hd : 0 < dimension k := by have := dimension_ge k; omega
  have hg : 0 < groups k := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast coverage k hk

noncomputable def target (k : ℕ) :=
  reduced (L k) (native k) (publicSamples k) (wideRadius k) (retries k) (D k) (k+1) (Y k)

theorem approximation (hl : Hard cubic) (hd : Small D P)
    (m : ℕ) (hm : ∀ k s, (Y k s).length ≤ m) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        target D Y L k|) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  have he := Mask.Transport.Flood.loss_negligible (fun k ↦ 2^(H k+1)) (2 * Flip.Original.size) (by
    intro k
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Flip.Original.size_eq,pow_succ']
    have hw : 0 < GSWOneCircular.weight k := by unfold GSWOneCircular.weight; positivity
    exact (Nat.mul_le_mul_left 2 (width (L k).toLabels)).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))
  have hp : negligible (fun k ↦ ENNReal.ofReal
      ((1 + ((k+1:ℕ):ℝ)^8)^m * (b k + (1/2)^cubic k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul
      (negligible_ofReal_add hb hsmall) ((1+(Polynomial.X+1)^8)^m))
    intro k
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one,Nat.cast_add,Nat.cast_pow,Nat.cast_one,le_refl]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he hp)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hc : ∀ e : LayoutAt cubic k,
      Controlled (native k) (publicSamples k) e (fresh k) (D k) (b k) := by
    intro e a t
    exact hu k _ (hd k) e (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  apply ENNReal.ofReal_le_ofReal
  simpa only [target,fresh] using
    reduction (L k) _ _ _ _ _ (t := k+1) (by omega) (full_span k) hb0 hc (Y k) (hm k)

theorem circular_iff (hl : Hard cubic) (hd : Small D P)
    (m : ℕ) (hm : ∀ k s, (Y k s).length ≤ m) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D Y L k)) := by
  have h := approximation D Y L hl hd m hm
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged
