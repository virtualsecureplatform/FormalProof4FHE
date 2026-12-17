import FormalProof4FHE.LWE.GSWOneCircularSwitchFlux
import FormalProof4FHE.LWE.GSWOneCircularCommon

/-! # Affine interpolation on a binary Hadamard code and dual Walsh support -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball

variable {n h q d : ℕ} [NeZero q]

structure Labels (n h : ℕ) where
  label : Fin n → Bits h
  pos : Bits h → Fin n
  right : ∀ a, label (pos a) = a

variable (C : Labels n h)

def word (u : Bits h) : Bits n := fun i ↦ decide (Parity.walsh (C.label i) u = -1)

theorem sign (i : Fin n) (u : Bits h) :
    Parity.bitSign (word C u i) = Parity.walsh (C.label i) u := by
  rcases Parity.unit (C.label i) u with he|he <;> simp [Parity.bitSign,word,he]

theorem product (a u v : Bits h) :
    Parity.walsh a (Parity.combine u v) = Parity.walsh a u * Parity.walsh a v := by
  unfold Parity.walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold Parity.combine
  cases a i <;> cases u i <;> cases v i <;> rfl

theorem linear (u v : Bits h) :
    word C (Parity.combine u v) = Parity.combine (word C u) (word C v) := by
  funext i
  rcases Parity.unit (C.label i) u with h₁|h₁ <;>
    rcases Parity.unit (C.label i) v with h₂|h₂ <;> simp [word,product,h₁,h₂,Parity.combine]

omit [NeZero q] in
theorem orthogonal (u v : Bits h) :
    (∑ a : Bits h, (Parity.walsh a u : ZMod q) * Parity.walsh a v) =
      if u = v then (2:ZMod q)^h else 0 := by
  have hi : (∑ a : Bits h, Parity.walsh a u * Parity.walsh a v) =
      if u = v then (2:ℤ)^h else 0 := by
    have hr := SearchFiber.orthogonal u v
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hr
    split <;> rename_i he
    · rw [ite_eq_left he] at hr
      exact_mod_cast hr
    · rw [ite_eq_right he] at hr
      exact_mod_cast hr
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_pow,Int.cast_ofNat,Int.cast_zero]
    using congrArg (fun x : ℤ ↦ (x : ZMod q)) hi

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Body" => Fin M → ZMod q

def high (s : Bits n) (j : Fin M) : ZMod q :=
  (((-reset g p s j).val / 2^h : ℕ) : ZMod q)

def coeff (s : Bits n) (a : Bits h) (j : Fin M) : ZMod q :=
  ∑ u, (Parity.walsh a u : ZMod q) *
    high (h := h) g p (Parity.combine s (word C u)) j

def table (s : Bits n) : Raw :=
  (Matrix.of fun i j ↦ ∑ a, if i = C.pos a then
    2 * (Parity.bitSign (s i) : ZMod q) * coeff C g p s a j else 0,
    fun j ↦ ∑ a, (Parity.bitSign (s (C.pos a)) : ZMod q) * coeff C g p s a j)

omit [NeZero q] in
theorem bit (x y : Bool) (z : ZMod q) :
    (Parity.bitSign x : ZMod q) * z -
      (if xor x y then (1:ZMod q) else 0) * (2 * (Parity.bitSign x : ZMod q) * z) =
    (Parity.bitSign y : ZMod q) * z := by
  cases x <;> cases y <;> simp [Parity.bitSign] <;> ring

theorem evaluation (s : Bits n) (u : Bits h) (j : Fin M) :
    phase g p (table C g p s) (Parity.combine s (word C u)) j =
      (2:ZMod q)^h * high (h := h) g p (Parity.combine s (word C u)) j := by
  let r := Parity.combine s (word C u)
  have ha : vecMul (binaryEmbed r) (table C g p s).1 j =
      ∑ a, (binaryEmbed r (C.pos a) : ZMod q) *
        (2 * (Parity.bitSign (s (C.pos a)) : ZMod q) * coeff C g p s a j) := by
    simp only [table,vecMul,dotProduct,of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp
  change _ - vecMul (binaryEmbed r) (table C g p s).1 j = _
  rw [ha]
  change (∑ a, (Parity.bitSign (s (C.pos a)) : ZMod q) * coeff C g p s a j) - _ = _
  rw [← Finset.sum_sub_distrib]
  have he (a : Bits h) := bit (s (C.pos a)) (word C u (C.pos a)) (coeff C g p s a j)
  simp only [binaryEmbed,r,Parity.combine,he,sign,C.right]
  simp only [coeff,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,orthogonal]
  simp

def low (h : ℕ) (s : Bits n) : Body :=
  fun j ↦ (((-reset g p s j).val % 2^h : ℕ) : ZMod q)

theorem offset (s : Bits n) (u : Bits h) :
    let r := Parity.combine s (word C u)
    phase g p (table C g p s) r + low g p h r = -reset g p r := by
  intro r
  funext j
  simp only [Pi.add_apply,r,evaluation,high,low,Pi.neg_apply]
  rw [← Nat.cast_ofNat (R := ZMod q) (n := 2),← Nat.cast_pow,← Nat.cast_mul,
    ← Nat.cast_add,add_comm,Nat.mod_add_div,ZMod.natCast_zmod_val]

variable (R rounds : ℕ) (D : Observer g n p)
local notation "χ" => UniformInterval.sample q R rounds
local notation "Mat" => Masks q n M
local notation "F" => Mask.smooth g p χ D

theorem noise (s : Bits n) (A : Mat) (x : Body) :
    |F A (x + low g p h s) - F A x| ≤ Reduction.loss M R rounds (2^h) := by
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum M χ (low g p h s)
  have hd := (tvDist_bind_right_le (fun e ↦ liftObserver g n p D (A, x + e)) _ _).trans hi
  have hb := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hd
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at hb
  unfold Mask.smooth
  simp only [add_assoc]
  refine hb.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin M, (((2^h : ℕ) : ℝ) / (2 * R + 1) +
    2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hh : (LatticeCrypto.centeredRepr (low g p h s i)).natAbs ≤ 2^h :=
    (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
      (Nat.mod_lt _ (by positivity)).le
  gcongr

theorem average (s : Bits n) (v : Body) :
    complete g p χ D s v =
      𝔼 A : Mat, F A (vecMul (binaryEmbed s) A + (-reset g p s + v)) := by
  simp only [complete,score,Twin.fixed,bind_assoc,pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have he (f : Body) :
      vecMul (binaryEmbed s) A + f + vecMul (binaryEmbed s) (Layout.affine g n p) +
        Layout.cross g n p (binaryEmbed s) + v =
      vecMul (binaryEmbed s) A + (-reset g p s + v) + f := by
    unfold reset
    abel
  simp only [he,Mask.smooth]

theorem near (s : Bits n) (u : Bits h) :
    let r := Parity.combine s (word C u)
    |response g p χ D r 0 - affine g p χ D (table C g p s) r| ≤
      Reduction.loss M R rounds (2^h) := by
  intro r
  unfold affine response
  rw [sub_sub_sub_cancel_right,average,average,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [add_zero,show -reset g p r + (phase g p (table C g p s) r + reset g p r) =
    phase g p (table C g p s) r by abel,← show phase g p (table C g p s) r +
      low g p h r = -reset g p r from offset C g p s u,← add_assoc]
  exact noise g p R rounds D r A _

def dual (z : Bits n) := ∀ u, Parity.walsh z (word C u) = 1

open scoped Classical in
theorem cancel (z : Bits n) :
    (𝔼 u, (Parity.walsh z (word C u) : ℝ)) = if dual C z then 1 else 0 := by
  split
  next hz => simp [show ∀ u, Parity.walsh z (word C u) = 1 from hz]
  next hz =>
    obtain ⟨u,hu⟩ := not_forall.mp hz
    have he := (Parity.unit z (word C u)).resolve_left hu
    let f := fun v ↦ (Parity.walsh z (word C v) : ℝ)
    have hh : (𝔼 v, -f v) = 𝔼 v, f v := by
      refine Fintype.expect_equiv (Parity.flipBy u) _ _ fun v ↦ ?_
      change _ = (Parity.walsh z (word C (Parity.combine u v)) : ℝ)
      rw [linear,product,he]
      simp [f]
    rw [Finset.expect_neg_distrib] at hh
    change (𝔼 v, f v) = 0
    linarith

theorem word_zero (u : Bits h) : word C u = Parity.emptyBits ↔ u = Parity.emptyBits := by
  constructor
  · intro hu
    funext i
    have he := sign C (C.pos (unit i)) u
    rw [hu,C.right] at he
    have hh : Parity.walsh (unit i) u = Parity.walsh u (unit i) := by
      simp [Parity.walsh,Bool.and_comm]
    rw [hh] at he
    have ht := unit_sign i u
    rw [← he] at ht
    cases hi : u i <;> simp [hi,Parity.emptyBits,Parity.bitSign] at ht ⊢
    norm_num at ht
  rintro rfl
  funext i
  simp [word,Parity.emptyBits,Parity.walsh,Parity.bitSign]

open scoped Classical in
theorem fraction :
    ((Finset.univ.filter (dual C)).card : ℝ) * 2^h = 2^n := by
  have he : (∑ z, 𝔼 u, (Parity.walsh z (word C u) : ℝ)) =
      ((Finset.univ.filter (dual C)).card : ℝ) := by simp [cancel]
  rw [← he,← Finset.expect_sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [Parity.orthogonal,word_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

open scoped Classical in
noncomputable def project (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :=
  ∑ z ∈ Finset.univ.filter (dual C), mode G ys t z

theorem projection (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :
    project C G ys t = 𝔼 u, Ball.Many.residual t (moved G (word C u)) ys := by
  classical
  have he (u : Bits h) : Ball.Many.residual t (moved G (word C u)) ys =
      ∑ z, (Parity.walsh z (word C u) : ℝ) * mode G ys t z :=
    Finset.sum_congr rfl fun _ _ ↦ moved_mode _ _ _ _ _
  simp only [he,Finset.expect_sum_comm,← Finset.expect_mul,cancel]
  simp [project,Finset.sum_filter]

open scoped Classical in
theorem support_sum (G : Bits n → ℝ) (ys : List (Bits n)) (t : ℕ) :
    project C G ys t =
      ∑ z ∈ Finset.univ.filter (fun z ↦ dual C z ∧ ∀ y ∈ ys, reach t < (diffSet y z).card),
        mode G ys t z := by
  symm
  apply Finset.sum_subset
  · exact fun _ hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.1⟩
  intro z hz hn
  have he : ¬ ∀ y ∈ ys, reach t < (diffSet y z).card :=
    fun hy ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2,hy⟩)
  push Not at he
  exact Ball.Many.outside _ _ _ he

noncomputable def model (s : Bits n) := moved (affine g p χ D (table C g p s)) s

theorem model_value (s : Bits n) (u : Bits h) :
    moved (model C g p R rounds D s) (word C u) Parity.emptyBits =
      affine g p χ D (table C g p s) (Parity.combine s (word C u)) := by
  have he : Parity.combine (word C u) Parity.emptyBits = word C u := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  rw [moved,he,model,moved]

local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

theorem local_bound {t : ℕ} (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (s : Bits n) (ys : List (Bits n)) :
    |(𝔼 u, response g p χ D (Parity.combine s (word C u)) 0) -
      project C (model C g p R rounds D s) ys t| ≤
      Reduction.loss M R rounds (2^h) + error t d ys.length b := by
  have hs : smallOn d b (model C g p R rounds D s) := by
    apply Flux.shift
    intro e c
    simp_rw [Edges.restrict]
    exact exterior_bound g p χ D _ (hc e) _ _
  rw [projection,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  refine (abs_sub_le _ (moved (model C g p R rounds D s) (word C u) Parity.emptyBits) _).trans
    (add_le_add ?_ (Ball.Many.reduction ht hn hb _ ?_ (Flux.shift hs _) ys))
  · rw [model_value]
    exact near C g p R rounds D s u
  intro x
  have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold moved model moved affine response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

include C in
theorem width : 2^h ≤ n := by
  have hi : Function.Injective C.pos := Function.LeftInverse.injective C.right
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective _ hi

theorem exists_labels (hn : 2^h ≤ n) : Nonempty (Labels n h) := by
  have hi : Fintype.card (Bits h) ≤ Fintype.card (Fin n) := by
    simpa [Bits,Fintype.card_fun] using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hi
  exact ⟨Function.invFun f,f,Function.leftInverse_invFun f.injective⟩

theorem average_word (Z : Bits n → ℝ) :
    (𝔼 s, 𝔼 u, Z (Parity.combine s (word C u))) = 𝔼 s, Z s := by
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun u _ ↦ ?_).trans
    (Finset.expect_const Finset.univ_nonempty _)
  refine Fintype.expect_equiv (Parity.flipBy (word C u)) _ _ fun s ↦ ?_
  exact congrArg Z (by funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm])

noncomputable def reduced (t : ℕ) (Y : Bits n → List (Bits n)) :=
  |𝔼 s, project C (model C g p R rounds D s) (Y s) t|

theorem reduction {t : ℕ} (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ e : BlockE, Controlled g p e χ D b)
    (Y : Bits n → List (Bits n)) {m : ℕ} (hm : ∀ s, (Y s).length ≤ m) :
    |advantage g n p χ D - reduced C g p R rounds D t Y| ≤
      Reduction.loss M R rounds (2^h) + (1 + (t:ℝ)^8)^m * (b + (1/2)^d) := by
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
  {H : ℕ → ℕ} (L : ∀ k, Labels (dimension k) (H k))

noncomputable def largest (k : ℕ) : Labels (dimension k) (Nat.log 2 (dimension k)) :=
  Classical.choice (exists_labels (Nat.pow_log_le_self 2 (by have := dimension_ge k; omega)))

open scoped Classical in
theorem sparse (k : ℕ) :
    ((Finset.univ.filter (dual (largest k))).card : ℝ) * dimension k < 2 * 2^(dimension k) := by
  have ht := Nat.lt_pow_succ_log_self Nat.one_lt_two (dimension k)
  rw [pow_succ] at ht
  have hl : (dimension k:ℝ) < 2^Nat.log 2 (dimension k) * 2 := by exact_mod_cast ht
  have hp : 0 < ((Finset.univ.filter (dual (largest k))).card : ℝ) := by
    by_contra! he
    have hx := mul_nonpos_of_nonpos_of_nonneg he (show 0 ≤ (2:ℝ)^Nat.log 2 (dimension k) by positivity)
    rw [fraction] at hx
    exact not_lt_of_ge hx (by positivity)
  refine (mul_lt_mul_of_pos_left hl hp).trans_eq ?_
  rw [← mul_assoc,fraction,mul_comm]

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
  have he := Mask.Transport.Flood.loss_negligible (fun k ↦ 2^(H k)) Flip.Original.size (by
    intro k
    rw [Flip.Original.size_eq]
    have hw : 0 < GSWOneCircular.weight k := by unfold GSWOneCircular.weight; positivity
    exact (width (L k)).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))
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

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard
