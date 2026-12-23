import FormalProof4FHE.LWE.GSWOneCircularSwitchBalance

/-! # Arbitrary weighted changes around a complete set of paired slots -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Balance.Network
open Orbit Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Partial.Graph Partial.Graph.Owners.Combined.Active

section Finite
variable {n m d : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n)
  (f : Fin (m-d) ⊕ Fin m ≃ Fin (n-d))
  (L : Bits m → (Fin d ⊕ Fin (m-d) ≃ Fin m))

variable {q : ℕ}
abbrev Weights (q n m : ℕ) := Bits m → Pivots q n

def parity (r : Bits n) : Bits m :=
  fun i ↦ xor (r (e (.inr i))) (r (e (.inl i)))

theorem parity_secret (b : Bits m) (c : Bits (m-d)) (s : Bits d) :
    parity e (secret e L b c s) = b := by
  funext i
  simp [parity,secret,join,Parity.combine]

def free (b : Bits m) (i : Fin n) := ((L b).symm (slot e i)).isLeft

def covers (W : Weights q n m) (b : Bits m) : Prop :=
  ∀ u, slot e (Half.pair u).1 ≠ slot e (Half.pair u).2 →
    free e L b (Half.pair u).1 = true → free e L b (Half.pair u).2 = true → W b u = 1

theorem frozen (b : Bits m) (c : Bits (m-d)) (s : Bits d) (i : Fin n)
    (hi : free e L b i ≠ true) :
    delta (q := q) (secret e L b c Parity.emptyBits) (secret e L b c s) i = 0 := by
  unfold free at hi
  simp only [delta,binaryEmbed,bit,join,Equiv.coe_fn_mk]
  cases h : (L b).symm (slot e i) <;> simp_all

theorem support (W : Weights q n m) (b : Bits m) (hc : covers e L W b)
    (c : Bits (m-d)) (s : Bits d) (u : Triangle.Index n) :
    (1 - W b u) * patch e (secret e L b c Parity.emptyBits) (secret e L b c s) u = 0 := by
  unfold patch change
  split
  · exact mul_zero _
  next h =>
    by_cases hi : free e L b (Half.pair u).1 = true
    · by_cases hj : free e L b (Half.pair u).2 = true
      · simp [hc u h hi hj]
      · simp [frozen e L b c s _ hj]
    · simp [frozen e L b c s _ hi]

def origin (b : Bits m) : Bits n := join e Bool (Parity.emptyBits,b)

theorem all_slots (b : Bits m) (c : Bits (m-d)) (s : Bits d) :
    let x := secret e L b c s
    base (q := q) e (origin e b) - (∑ i, (binaryEmbed x i : ZMod q) • slope e (origin e b) i) =
      Triangle.signal 0 x + patch e (origin e b) x := by
  let K : Bits m → (Fin m ⊕ Fin (m-m) ≃ Fin m) := fun _ ↦ Prefix.splitAt le_rfl
  let x := join (L b) Bool (s,c)
  have ha (z : Bits m) : secret e K b Parity.emptyBits z =
      join e Bool (z,Parity.combine b z) := by
    have he : join (K b) Bool (z,Parity.emptyBits) = z := by
      funext i
      have hi : K b (.inl i) = i := Fin.ext rfl
      have hu := (K b).symm_apply_apply (.inl i)
      rw [hi] at hu
      simp [join,hu]
    simp only [secret,he]
  have hz : secret e K b Parity.emptyBits Parity.emptyBits = origin e b := by
    rw [ha,show Parity.combine b Parity.emptyBits = b by funext i; simp [Parity.combine,Parity.emptyBits]]
    rfl
  have ht := interpolate (q := q) e K b Parity.emptyBits x
  dsimp only at ht
  rw [hz,ha] at ht
  exact ht

def blend (w r t : Pivots q n) : Pivots q n := fun u ↦ w u * r u + (1 - w u) * t u

variable (W : Weights q n m)

theorem weighted (b : Bits m) (hc : covers e L W b) (c : Bits (m-d)) (s : Bits d) :
    let y := secret e L b c Parity.emptyBits
    let x := secret e L b c s
    blend (W b) (base e (origin e b)) (base e y) -
      (∑ i, (binaryEmbed x i : ZMod q) •
        blend (W b) (slope e (origin e b) i) (slope e y i)) =
      Triangle.signal 0 x + W b * patch e (origin e b) x := by
  dsimp only
  funext u
  have ha := congrFun (all_slots (q := q) e L b c s) u
  have hb := congrFun (interpolate (q := q) e L b c s) u
  have hz := support e L W b hc c s u
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,blend,mul_add,mul_left_comm (binaryEmbed _ _ : ZMod q) (W b u),
    mul_left_comm (binaryEmbed _ _ : ZMod q) (1 - W b u),Finset.sum_add_distrib,
    ← Finset.mul_sum] at ha hb ⊢
  linear_combination (W b u) * ha + (1 - W b u) * hb + hz

variable [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)

def model (r : Bits n) :=
  let b := parity e r
  Restriction.internal (whole n) g p r + Orbit.spread (whole n) g p
    (W b * patch e (origin e b) r)

def move (b : Bits m) (c : Bits (m-d)) : BatchTranscript (ZMod q) n (errorCount g n p) :=
  let y := secret e L b c Parity.emptyBits
  (fun i ↦ Orbit.spread (whole n) g p
     (blend (W b) (slope e (origin e b) i) (slope e y i)),
   Orbit.spread (whole n) g p (blend (W b) (base e (origin e b)) (base e y)))

theorem simulate (b : Bits m) (hc : covers e L W b) (c : Bits (m-d)) (s : Bits d) :
    model e W g p (secret e L b c s) = phase g p (move e L W g p b c) (secret e L b c s) := by
  have ht := congrArg (Corner.linear (whole n) g p) (weighted e L W b hc c s)
  simp only [map_sub,map_sum,map_smul,map_add] at ht
  rw [model,parity_secret,← Orbit.phase]
  refine ht.symm.trans ?_
  unfold phase move
  congr 1
  funext j
  rw [Finset.sum_apply]
  rfl

def plan (v : Bits (n-d)) := move e L W g p (cell f v).2 (cell f v).1

theorem agree (v : Bits (n-d)) (s : Bits d) (h : covers e L W (cell f v).2) :
    model e W g p (encode e f L (v,s)) =
    piece g p (tiles e f L) (plan e f L W g p) (encode e f L (v,s)) := by
  have he : (tiles e f L).code = encode e f L := rfl
  simp only [piece,he,Equiv.symm_apply_apply]
  exact simulate e L W g p _ h _ s

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

open scoped Classical in
noncomputable def miss := 𝔼 b : Bits m, if covers e L W b then (0:ℝ) else 1

theorem distance :
    |accept g p D (whole n) χ (model e W g p) -
      accept g p D (whole n) χ (piece g p (tiles e f L) (plan e f L W g p))| ≤
        miss e L W := by
  classical
  unfold miss
  have he (F : Bits n → ℝ) : (𝔼 r, F r) = 𝔼 x, F (encode e f L x) :=
    (Fintype.expect_equiv (encode e f L) _ _ fun _ ↦ rfl).symm
  have hv (F : Bits (n-d) → ℝ) : (𝔼 v, F v) = 𝔼 z, F (join f Bool z) :=
    (Fintype.expect_equiv (join f Bool) _ _ fun _ ↦ rfl).symm
  rw [disintegrate,disintegrate,← Finset.expect_sub_distrib,he,
    ← Finset.univ_product_univ,Finset.expect_product,hv,
    ← Finset.univ_product_univ,Finset.expect_product]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans ?_
  refine Finset.expect_le_expect fun b _ ↦ ?_
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  split
  next h =>
    rw [agree e f L W g p _ _ (by simpa [cell] using h),sub_self,abs_zero]
  next =>
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
    have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
    unfold score
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩


include f in
theorem bound {ε : ℝ}
    (h : ∀ u : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p u χ D ε) :
    |gapAt g p D (whole n) χ (model e W g p)| ≤ ε + ε + miss e L W := by
  let J := tiles e f L
  let T := plan e f L W g p
  refine (abs_sub_le _ (accept g p D (whole n) χ (piece g p J T)) _).trans ?_
  rw [add_comm (ε + ε)]
  exact add_le_add (distance e f L W g p χ D) (piece_bound g p χ D J h T)

variable (hd : d ≤ m)

noncomputable def weights (t : ℕ) : Weights q n m := fun b u ↦
  if d ≤ (ones b).card ∧ (index e (Half.pair u).1 (Half.pair u).2).val < t ∧
    free e (choose hd) b (Half.pair u).1 = true ∧ free e (choose hd) b (Half.pair u).2 = true
  then 1 else 0

omit [NeZero q] in
theorem active (b : Bits m) (c : Bits (m-d)) (s : Bits d) (i : Fin n)
    (hi : free e L b i = true) :
    delta (q := q) (secret e L b c Parity.emptyBits) (secret e L b c s) i =
      delta (origin e b) (secret e L b c s) i := by
  have ha : secret e L b c Parity.emptyBits i = origin e b i := by
    rw [bit]
    unfold free at hi
    have hz : join (L b) Bool (Parity.emptyBits,c) (slot e i) = false := by
      simp only [join,Equiv.coe_fn_mk]
      cases h : (L b).symm (slot e i) <;> simp_all [Parity.emptyBits]
    rw [hz]
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [origin,join,side,slot,Parity.emptyBits]
  simp [delta,binaryEmbed,ha]

omit [NeZero q] in
theorem at_step (t : ℕ) (r : Bits n) (u : Triangle.Index n) :
    partialChange (q := q) e f hd t r (Half.pair u).1 (Half.pair u).2 =
      (weights (q := q) e hd t (parity e r) * patch (q := q) e (origin e (parity e r)) r) u := by
  obtain ⟨⟨v,s⟩,rfl⟩ := (encode e f (choose hd)).surjective r
  let b := (cell f v).2
  let c := (cell f v).1
  have he : encode e f (choose hd) (v,s) = secret e (choose hd) b c s := rfl
  simp only [partialChange,correctionAt,Equiv.symm_apply_apply]
  simp only [he,parity_secret,Pi.mul_apply,
    weights,patch,change]
  clear he
  unfold b c
  generalize (cell f v).2 = B at *
  generalize (cell f v).1 = C at *
  by_cases hi : free e (choose hd) B (Half.pair u).1 = true
  · by_cases hj : free e (choose hd) B (Half.pair u).2 = true
    · simp only [hi,hj,and_true,active e _ B C s _ hi,active e _ B C s _ hj]
      split_ifs <;> simp_all
    · simp [hj,frozen e _ B C s _ hj]
  · simp [hi,frozen e _ B C s _ hi]

theorem stage_eq (t : ℕ) :
    stage e f g p hd χ D t = accept g p D (whole n) χ (model e (weights e hd t) g p) := by
  unfold stage model
  simp only [at_step]



variable {r w : ℕ}

theorem earlier {S : Groups m} {h : r ≤ S.card} {i j : Fin m}
    (hi : i ∈ Interaction.inside h) (hj : j ∈ S) (hlt : j < i) :
    j ∈ Interaction.inside h := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨v,hv⟩ := (S.orderIsoOfFin rfl).surjective ⟨j,hj⟩
  have hvu : v < Fin.castLE h u := by
    apply (S.orderIsoOfFin rfl).lt_iff_lt.mp
    rw [hv]
    exact hlt
  exact Finset.mem_map.mpr ⟨⟨v.val,lt_trans hvu u.isLt⟩,Finset.mem_univ _,congrArg Subtype.val hv⟩

def initial (hw : w ≤ m) (b : Bits m) : Bits w := fun i ↦ b (Fin.castLE hw i)

theorem early {b : Bits m} {h : r ≤ (ones b).card} (hw : w ≤ m)
    (hp : r ≤ (ones (initial hw b)).card) {i : Fin m} (hi : i ∈ Interaction.inside h) :
    i.val < w := by
  by_contra! hn
  let S := (ones (initial hw b)).map (Fin.castLEEmb hw)
  have hlt (j : Fin m) (hj : j ∈ S) : j < i := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    exact Fin.lt_def.mpr (lt_of_lt_of_le v.isLt hn)
  have sub : S ⊆ Interaction.inside h := by
    intro j hj
    apply earlier hi _ (hlt j hj)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  have he : S = Interaction.inside h := Finset.eq_of_subset_of_card_le sub (by
    simpa [S,inside_card] using hp)
  exact lt_irrefl i (hlt i (he.symm ▸ hi))

theorem selected {S : Groups m} (h : r ≤ S.card) (i : Fin m) :
    ((Interaction.layout h).symm i).isLeft = true ↔ i ∈ Interaction.inside h := by
  obtain ⟨u,rfl⟩ := (Interaction.layout h).surjective i
  rw [Equiv.symm_apply_apply]
  cases u with
  | inl j => exact iff_of_true rfl (((Interaction.inside h).orderIsoOfFin (inside_card h)) j).property
  | inr j =>
    refine iff_of_false (by simp) ?_
    exact Finset.mem_compl.mp (((Interaction.inside h)ᶜ.orderIsoOfFin
      (by simp [Finset.card_compl,inside_card])) j).property

omit [NeZero q] in
theorem covered (hr : r ≤ d) (hw : w ≤ m) (t : ℕ) (ht : m*w ≤ t)
    (b : Bits m) (hb : d ≤ (ones b).card) (hp : r ≤ (ones (initial hw b)).card) :
    covers e (choose (hr.trans hd)) (weights (q := q) e hd t) b := by
  intro u _ hi hj
  have ha (i : Fin n) (h : free e (choose (hr.trans hd)) b i = true) :
      free e (choose hd) b i = true ∧ (slot e i).val < w := by
    rw [free,choose,dite_eq_left (hr.trans hb),selected] at h
    refine ⟨?_,early hw hp h⟩
    rw [free,choose,dite_eq_left hb,selected]
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨Fin.castLE hr j,Finset.mem_univ _,he⟩
  have hx : (index e (Half.pair u).1 (Half.pair u).2).val < t := by
    let i := slot e (Half.pair u).1
    let j := slot e (Half.pair u).2
    have hl : (min i j).val < w := lt_of_le_of_lt (Fin.le_def.mp (min_le_left _ _)) (ha _ hi).2
    have hm := Nat.mul_le_mul_left m (show (min i j).val + 1 ≤ w from hl)
    rw [Nat.mul_succ] at hm
    change (max i j).val + m * (min i j).val < t
    have := (max i j).isLt
    omega
  simp [weights,hb,hx,(ha _ hi).1,(ha _ hj).1]

theorem initial_mean (hw : w ≤ m) (F : Bits w → ℝ) :
    (𝔼 b, F (initial hw b)) = 𝔼 u, F u := by
  let E := Prefix.splitAt hw
  have he (z : Bits w × Bits (m-w)) : initial hw (join E Bool z) = z.1 := by
    funext i
    have hi : E (.inl i) = Fin.castLE hw i := Fin.ext rfl
    unfold initial
    rw [← hi]
    simp [join]
  rw [← Fintype.expect_equiv (join E Bool) (fun z ↦ F z.1) (fun b ↦ F (initial hw b))
    (fun z ↦ by rw [he]),← Finset.univ_product_univ,Finset.expect_product]
  simp

omit [NeZero q] in
theorem prob {k : ℕ} (hr : r ≤ d) (hw : w ≤ m) (t : ℕ) (ht : m*w ≤ t)
    (hm : 3*(d+k) ≤ m) (hp : 3*(r+k) ≤ w) :
    miss e (choose (hr.trans hd)) (weights (q := q) e hd t) ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  classical
  have hh := rare hp
  rw [← initial_mean hw] at hh
  refine le_trans ?_ (add_le_add (rare hm) hh)
  rw [← Finset.expect_add_distrib]
  unfold miss
  refine Finset.expect_le_expect fun b _ ↦ ?_
  by_cases hb : d ≤ (ones b).card
  · by_cases hx : r ≤ (ones (initial hw b)).card
    · simp [covered e hd hr hw t ht b hb hx,hb,hx]
    · simp [hb,hx]; split <;> norm_num
  · simp [hb]; split <;> split <;> norm_num

variable (F : Fin (m-r) ⊕ Fin m ≃ Fin (n-r))
include F in
theorem late {k : ℕ} (hr : r ≤ d) (hw : w ≤ m) (t : ℕ) (ht : m*w ≤ t)
    (hm : 3*(d+k) ≤ m) (hp : 3*(r+k) ≤ w) {ε : ℝ}
    (h : ∀ u : Fin r ⊕ Fin (n-r) ≃ Fin n, Controlled g p u χ D ε) :
    |stage e f g p hd χ D t - score (zero g n p χ) D| ≤
      ε + ε + ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  rw [stage_eq]
  exact (bound e F (choose (hr.trans hd)) (weights e hd t) g p χ D h).trans
    (add_le_add le_rfl (prob e hd hr hw t ht hm hp))

noncomputable def first (w : ℕ) :=
  |𝔼 t : Fin (m*w), (stage e f g p hd χ D t.val - stage e f g p hd χ D (t.val+1))|

theorem first_eq (hw : 0 < m*w) :
    |accept g p D (whole n) χ (Restriction.internal (whole n) g p) -
      stage e f g p hd χ D (m*w)| = ((m*w : ℕ) : ℝ) * first e f g p χ D hd w := by
  let A := stage e f g p hd χ D
  have hz : A 0 = accept g p D (whole n) χ (Restriction.internal (whole n) g p) := by
    have h : Orbit.spread (whole n) g p 0 = 0 := (Corner.linear (whole n) g p).map_zero
    simp only [A,stage,partialChange,Nat.not_lt_zero,↓reduceIte]
    change accept _ _ _ _ _ (fun r ↦ _ + Orbit.spread (whole n) g p 0) = _
    simp only [h,add_zero]
  unfold first
  rw [← hz,Fintype.expect_eq_sum_div_card,Fintype.card_fin,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (m*w) : (0:ℝ) ≤ ((m*w : ℕ) : ℝ)),
    mul_div_cancel₀ _ (by positivity : ((m*w : ℕ) : ℝ) ≠ 0)]
  congr 1
  rw [Finset.sum_fin_eq_sum_range,← Finset.sum_range_sub' A (m*w)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def cutoff (k : ℕ) := 3*(cubic k+k)

theorem uniform {P : Polynomial ℕ} (hl : Hard cubic) (D : ∀ k, ViewObserver k)
    (hs : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
    ∀ k (e : Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k))
      (W : Weights (modulus k) (dimension k) (width k)) L,
      |gapAt (native k) (publicSamples k) (D k) (whole (dimension k)) (fresh k)
        (model e W (native k) (publicSamples k))| ≤ ε k +
        miss (d := cubic k) e L W := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro k e W L
  apply bound e (outside k)
  intro u x t
  exact h k _ (hs k) u (fun _ ↦ x) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

set_option maxHeartbeats 600000 in
theorem uniform_late {P : Polynomial ℕ} (hl : Hard cubic) (D : ∀ k, ViewObserver k)
    (hs : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
    ∀ k (e : Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k))
      {d : ℕ} (f : Fin (width k-d) ⊕ Fin (width k) ≃ Fin (dimension k-d))
      (hd : d ≤ width k), cubic k ≤ d → 3*(d+k) ≤ width k →
      ∀ t, width k * cutoff k ≤ t →
      |stage e f (native k) (publicSamples k) hd (fresh k) (D k) t -
        score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  have hn : negligible (fun k : ℕ ↦ ENNReal.ofReal ((1/2:ℝ)^k)) :=
    DiscreteGaussianTail.half_pow_negligible
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hε hε)
    (negligible_ofReal_add hn hn),?_⟩
  intro k e d f hd hr hm t ht
  apply late e f (native k) (publicSamples k) (fresh k) (D k) hd (outside k) hr (w := cutoff k) (by unfold cutoff; omega)
    t ht hm le_rfl
  intro u x z
  exact h k _ (hs k) u (fun _ ↦ x) (fun _ ↦ z) (fun _ ↦ ⟨0,by simp⟩)

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic) (D : ∀ k, ViewObserver k)
    (hs : Small D P) (E : ∀ k, Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k))
    {a : ℕ → ℕ} (F : ∀ k, Fin (width k-a k) ⊕ Fin (width k) ≃ Fin (dimension k-a k))
    (ha : ∀ k, a k ≤ width k)
    (hc : ∀ᶠ k in Filter.atTop, cubic k ≤ a k ∧ 3*(a k+k) ≤ width k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        (((width k * cutoff k : ℕ) : ℝ) *
          first (E k) (F k) (native k) (publicSamples k) (fresh k) (D k) (ha k) (cutoff k))|) := by
  obtain ⟨ε,hε,h⟩ := uniform_late hl D hs
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [hc] with k hk
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < width k * cutoff k := by unfold width cutoff cubic; positivity
  rw [← first_eq _ _ _ _ _ _ _ hp,genuine _ _ _ (whole _) _]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold gapAt
  rw [sub_sub_sub_cancel_left]
  exact h k (E k) (F k) (ha k) hk.1 hk.2 _ le_rfl

theorem security {P : Polynomial ℕ} (hl : Hard cubic) (D : ∀ k, ViewObserver k)
    (hs : Small D P) (E : ∀ k, Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k))
    (he : negligible (fun k ↦ ENNReal.ofReal
      (first (E k) (outside k) (native k) (publicSamples k) (fresh k) (D k) (fits k) (cutoff k)))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have ha := approximation hl D hs E outside fits
    ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ⟨le_rfl,room k hk⟩)
  have ht : negligible (fun k ↦ ENNReal.ofReal (((width k * cutoff k : ℕ) : ℝ) *
      first (E k) (outside k) (native k) (publicSamples k) (fresh k) (D k) (fits k) (cutoff k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul he
      ((Polynomial.X+1)^5 * (3 * ((Polynomial.X+1)^3 + Polynomial.X))))
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    simp [width,cutoff,cubic]
  refine negligible_of_le ?_ (negligible_ofReal_add ha ht)
  intro k
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Balance.Network
