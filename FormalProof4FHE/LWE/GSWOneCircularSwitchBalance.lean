import FormalProof4FHE.LWE.GSWOneCircularSwitchSync
import FormalProof4FHE.LWE.GSWOneCircularSwitchActive

/-! # Pairing opposite coordinates of a uniform full secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Balance
open Orbit Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Partial.Graph Partial.Graph.Owners.Combined.Active

section Finite
variable {n m d : ℕ} (e : Fin m ⊕ Fin m ≃ Fin n)
  (f : Fin (m-d) ⊕ Fin m ≃ Fin (n-d))
  (L : Bits m → (Fin d ⊕ Fin (m-d) ≃ Fin m))

def cell (v : Bits (n-d)) := (join f Bool).symm v

def order (b : Bits m) : Fin d ⊕ Fin (n-d) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) f.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr (L b) (Equiv.refl _)).trans e))

def secret (b : Bits m) (c : Bits (m-d)) (s : Bits d) : Bits n :=
  let x := join (L b) Bool (s,c)
  join e Bool (x,Parity.combine b x)

def encode : Bits (n-d) × Bits d ≃ Bits n where
  toFun z := secret e L (cell f z.1).2 (cell f z.1).1 z.2
  invFun r :=
    let w := (join e Bool).symm r
    let b := Parity.combine w.2 w.1
    let x := (join (L b) Bool).symm w.1
    (join f Bool (x.2,b),x.1)
  left_inv := by
    rintro ⟨v,s⟩
    have hx (a b : Bits m) : Parity.combine (Parity.combine a b) b = a := by
      funext i; simp [Parity.combine]
    simp only [secret,Equiv.symm_apply_apply,hx,cell,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv := by
    intro r
    obtain ⟨⟨x,y⟩,rfl⟩ := (join e Bool).surjective r
    have hx (a b : Bits m) : Parity.combine (Parity.combine a b) b = a := by
      funext i; simp [Parity.combine]
    simp only [secret,cell,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply,hx]

def source (b : Bits m) (i : Fin (n-d)) : Option (Fin d) :=
  Sum.elim (fun _ ↦ none) (fun j ↦ ((L b).symm j).getLeft?) (f.symm i)

def off (b : Bits m) (c : Bits (m-d)) :=
  join f Bool (c,Parity.combine b (join (L b) Bool (Parity.emptyBits,c)))

theorem law (b : Bits m) (c : Bits (m-d)) (s : Bits d) :
    secret e L b c s = join (order e f L b) Bool
      (s,linked (source f L b) (off f L b c) s) := by
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | inl i =>
    obtain ⟨j,rfl⟩ := (L b).surjective i
    cases j <;> simp [secret,join,order,linked,source,off,copy,Parity.combine]
  | inr i =>
    obtain ⟨j,rfl⟩ := (L b).surjective i
    cases j <;> simp [secret,join,order,linked,source,off,copy,Parity.combine,Parity.emptyBits]

def tiles : Tiles n d where
  layout v := order e f L (cell f v).2
  sources v := source f L (cell f v).2
  offset v := off f L (cell f v).2 (cell f v).1
  code := encode e f L
  law _ _ := law e f L _ _ _

def slot (i : Fin n) : Fin m := Sum.elim id id (e.symm i)

def side (i : Fin n) (b : Bits m) : Bool := (e.symm i).isRight && b (slot e i)

theorem bit (b : Bits m) (c : Bits (m-d)) (s : Bits d) (i : Fin n) :
    secret e L b c s i = xor (side e i b) (join (L b) Bool (s,c) (slot e i)) := by
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp [secret,join,Parity.combine,slot,side]

variable {q : ℕ}

def delta (y x : Bits n) (i : Fin n) : ZMod q := binaryEmbed x i - binaryEmbed y i

def change (y x : Bits n) (i j : Fin n) : ZMod q :=
  if slot e i = slot e j then 0 else delta y x i * delta y x j

def patch (y x : Bits n) : Pivots q n :=
  fun u ↦ change e y x (Half.pair u).1 (Half.pair u).2

def base (y : Bits n) : Pivots q n := fun u ↦
  let i := (Half.pair u).1
  let j := (Half.pair u).2
  if slot e i = slot e j then 0 else binaryEmbed y i * binaryEmbed y j

def slope (y : Bits n) (a : Fin n) : Pivots q n := fun u ↦
  let i := (Half.pair u).1
  let j := (Half.pair u).2
  (if a = i then (if slot e i = slot e j then (if y i = y j then 1 else 0)
    else binaryEmbed y j) else 0) +
  (if a = j then (if slot e i = slot e j then 0 else binaryEmbed y i) else 0)

theorem paired (b : Bits m) (c : Bits (m-d)) (s : Bits d) (i j : Fin n)
    (h : slot e i = slot e j) :
    (binaryEmbed (secret e L b c s) i : ZMod q) * binaryEmbed (secret e L b c s) j =
      binaryEmbed (secret e L b c s) i *
        (if secret e L b c Parity.emptyBits i = secret e L b c Parity.emptyBits j
          then 1 else 0) := by
  simp only [binaryEmbed,bit,h]
  cases side e i b <;> cases side e j b <;>
    cases join (L b) Bool (s,c) (slot e j) <;>
    cases join (L b) Bool (Parity.emptyBits,c) (slot e j) <;> simp

theorem interpolate (b : Bits m) (c : Bits (m-d)) (s : Bits d) :
    let y := secret e L b c Parity.emptyBits
    let x := secret e L b c s
    base (q := q) e y - (∑ i, (binaryEmbed x i : ZMod q) • slope e y i) =
      Triangle.signal 0 x + patch e y x := by
  dsimp only
  funext u
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slope,base,
    Pi.add_apply,patch,change,Half.pair_rank,Triangle.signal_rank,pow_zero,one_mul,
    mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  by_cases h : slot e i = slot e j
  · rw [paired e L b c s i j h]
    simp [h,mul_ite]
  · simp [h,delta]
    ring

variable [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)

def translate (y : Bits n) : BatchTranscript (ZMod q) n (errorCount g n p) :=
  (fun i ↦ Orbit.spread (whole n) g p (slope e y i),Orbit.spread (whole n) g p (base e y))

theorem phase_eq (b : Bits m) (c : Bits (m-d)) (s : Bits d) :
    let y := secret e L b c Parity.emptyBits
    let x := secret e L b c s
    phase g p (translate e g p y) x =
      Restriction.internal (whole n) g p x + Orbit.spread (whole n) g p (patch e y x) := by
  dsimp only
  have ht := congrArg (Corner.linear (whole n) g p) (interpolate e L b c s)
  simp only [map_sub,map_sum,map_smul,map_add] at ht
  rw [← Orbit.phase]
  refine Eq.trans ?_ ht
  unfold phase translate
  congr 1
  funext j
  rw [Finset.sum_apply]
  rfl

variable (hd : d ≤ m)

noncomputable def choose (b : Bits m) : Fin d ⊕ Fin (m-d) ≃ Fin m :=
  if h : d ≤ (ones b).card then Interaction.layout h else Prefix.splitAt hd

omit [NeZero q] in
theorem opposite (b : Bits m) (hb : d ≤ (ones b).card) (i : Fin d) :
    b (choose hd b (.inl i)) = true := by
  rw [choose,dite_eq_left hb]
  have hi := Layers.Paired.in_part hb (Interaction.layout hb (.inl i))
    (by simp [Partial.block])
  exact (Finset.mem_filter.mp hi).2

omit [NeZero q] in
theorem balanced (b : Bits m) (hb : d ≤ (ones b).card) (c : Bits (m-d))
    (s : Bits d) (i : Fin m) :
    let y := secret e (choose hd) b c Parity.emptyBits
    let x := secret e (choose hd) b c s
    delta (q := q) y x (e (.inl i)) + delta y x (e (.inr i)) = 0 := by
  obtain ⟨j,rfl⟩ := (choose hd b).surjective i
  cases j with
  | inl j =>
    cases hs : s j <;>
      simp [delta,binaryEmbed,secret,join,Parity.combine,Parity.emptyBits,opposite hd b hb,hs]
  | inr j => simp [delta,binaryEmbed,secret,join,Parity.combine]

noncomputable def correctionAt (r : Bits n) (i j : Fin n) : ZMod q :=
  let z := (encode e f (choose hd)).symm r
  let b := (cell f z.1).2
  if d ≤ (ones b).card then
    change e (secret e (choose hd) b (cell f z.1).1 Parity.emptyBits) r i j
  else 0

omit [NeZero q] in
theorem zero_margin (r : Bits n) (i : Fin m) (j : Fin n) :
    correctionAt (q := q) e f hd r (e (.inl i)) j +
      correctionAt e f hd r (e (.inr i)) j = 0 := by
  obtain ⟨⟨v,s⟩,rfl⟩ := (encode e f (choose hd)).surjective r
  simp only [correctionAt,Equiv.symm_apply_apply]
  split
  next h =>
    simp only [change,slot,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq]
    split
    · exact add_zero _
    · rw [← add_mul]
      exact (congrArg (· * _) (balanced (q := q) e hd _ h (cell f v).1 s i)).trans (zero_mul _)
  next => exact add_zero _

omit [NeZero q] in
theorem symmetric (r : Bits n) (i j : Fin n) :
    correctionAt (q := q) e f hd r i j = correctionAt e f hd r j i := by
  simp only [correctionAt,change]
  simp only [eq_comm (a := slot e i) (b := slot e j),mul_comm]

omit [NeZero q] in
theorem rare {k : ℕ} (hm : 3*(d+k) ≤ m) :
    (𝔼 b : Bits m, if d ≤ (ones b).card then (0:ℝ) else 1) ≤ (1/2:ℝ)^k := by
  refine le_trans (b := 𝔼 b : Bits m, (2:ℝ)^d * (1/2:ℝ)^(ones b).card)
    (Finset.expect_le_expect fun b _ ↦ ?_) ?_
  · split
    · positivity
    next h =>
      rw [one_div,inv_pow,← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [← Finset.mul_expect,moment]
  calc
    _ ≤ (2:ℝ)^d * (((1/2+1)/2)^3)^(d+k) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
    _ ≤ (2:ℝ)^d * (1/2)^(d+k) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num

noncomputable def modified (r : Bits n) :=
  Restriction.internal (whole n) g p r + Orbit.spread (whole n) g p
    (fun u ↦ correctionAt e f hd r (Half.pair u).1 (Half.pair u).2)

noncomputable def shifts (v : Bits (n-d)) :=
  translate e g p (secret e (choose hd) (cell f v).2 (cell f v).1 Parity.emptyBits)

theorem agree (v : Bits (n-d)) (s : Bits d) (h : d ≤ (ones (cell f v).2).card) :
    modified e f g p hd (encode e f (choose hd) (v,s)) =
    piece g p (tiles e f (choose hd)) (shifts e f g p hd) (encode e f (choose hd) (v,s)) := by
  have he : (tiles e f (choose hd)).code = encode e f (choose hd) := rfl
  simp only [modified,piece,he,Equiv.symm_apply_apply,correctionAt,h,↓reduceIte]
  exact (phase_eq e (choose hd) g p _ _ s).symm

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

theorem close {k : ℕ} (hm : 3*(d+k) ≤ m) :
    |accept g p D (whole n) χ (modified e f g p hd) -
      accept g p D (whole n) χ (piece g p (tiles e f (choose hd)) (shifts e f g p hd))| ≤
        (1/2:ℝ)^k := by
  have he (F : Bits n → ℝ) : (𝔼 r, F r) = 𝔼 x, F (encode e f (choose hd) x) :=
    (Fintype.expect_equiv (encode e f (choose hd)) _ _ fun _ ↦ rfl).symm
  have hv (F : Bits (n-d) → ℝ) : (𝔼 v, F v) = 𝔼 z, F (join f Bool z) :=
    (Fintype.expect_equiv (join f Bool) _ _ fun _ ↦ rfl).symm
  rw [disintegrate,disintegrate,← Finset.expect_sub_distrib,he,
    ← Finset.univ_product_univ,Finset.expect_product,hv,
    ← Finset.univ_product_univ,Finset.expect_product]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (rare hm))
  refine Finset.expect_le_expect fun b _ ↦ ?_
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  split
  next h =>
    rw [agree e f g p hd _ _ (by simpa [cell] using h),sub_self,abs_zero]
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

noncomputable def restoration :=
  |accept g p D (whole n) χ (Restriction.internal (whole n) g p) -
    accept g p D (whole n) χ (modified e f g p hd)|

theorem bound {k : ℕ} (hm : 3*(d+k) ≤ m) {ε : ℝ}
    (h : ∀ u : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p u χ D ε) :
    |advantage g n p χ D - restoration e f g p hd χ D| ≤ ε + ε + (1/2:ℝ)^k := by
  refine (abs_sub_le _ (residual g p χ D (tiles e f (choose hd)) (shifts e f g p hd)) _).trans
    (add_le_add (comparison _ _ _ _ _ h _) ?_)
  unfold residual restoration
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact close e f g p hd χ D hm

def index (i j : Fin n) : Fin (m*m) :=
  finProdFinEquiv (min (slot e i) (slot e j),max (slot e i) (slot e j))

noncomputable def partialChange (t : ℕ) (r : Bits n) (i j : Fin n) : ZMod q :=
  if (index e i j).val < t then correctionAt e f hd r i j else 0

omit [NeZero q] in
theorem localized (t : ℕ) (r : Bits n) (i j : Fin n) (h : (index e i j).val ≠ t) :
    partialChange (q := q) e f hd (t+1) r i j = partialChange e f hd t r i j := by
  unfold partialChange
  simp only [show (index e i j).val < t+1 ↔ (index e i j).val < t by omega]

omit [NeZero q] in
theorem step_margin (t : ℕ) (r : Bits n) (i : Fin m) (j : Fin n) :
    partialChange (q := q) e f hd t r (e (.inl i)) j +
      partialChange e f hd t r (e (.inr i)) j = 0 := by
  have he : index e (e (.inl i)) j = index e (e (.inr i)) j := by simp [index,slot]
  rw [partialChange,partialChange,he]
  split
  · exact zero_margin e f hd r i j
  · exact add_zero _

omit [NeZero q] in
theorem step_symm (t : ℕ) (r : Bits n) (i j : Fin n) :
    partialChange (q := q) e f hd t r i j = partialChange e f hd t r j i := by
  have he : index e i j = index e j i := by simp [index,min_comm,max_comm]
  rw [partialChange,partialChange,he,symmetric]

noncomputable def stage (t : ℕ) :=
  accept g p D (whole n) χ (fun r ↦ Restriction.internal (whole n) g p r +
    Orbit.spread (whole n) g p (fun u ↦
      partialChange e f hd t r (Half.pair u).1 (Half.pair u).2))

noncomputable def single :=
  |𝔼 t : Fin (m*m), (stage e f g p hd χ D t.val - stage e f g p hd χ D (t.val+1))|

theorem telescope (hm : 0 < m) :
    restoration e f g p hd χ D = ((m*m : ℕ) : ℝ) * single e f g p hd χ D := by
  let F := stage e f g p hd χ D
  have hz : F 0 = accept g p D (whole n) χ (Restriction.internal (whole n) g p) := by
    have h : Orbit.spread (whole n) g p 0 = 0 := (Corner.linear (whole n) g p).map_zero
    simp only [F,stage,partialChange,Nat.not_lt_zero,↓reduceIte]
    change accept _ _ _ _ _ (fun r ↦ _ + Orbit.spread (whole n) g p 0) = _
    simp only [h,add_zero]
  have ht : F (m*m) = accept g p D (whole n) χ (modified e f g p hd) := by
    simp only [F,stage,partialChange,Fin.isLt,↓reduceIte]
    rfl
  unfold restoration single
  rw [← hz,← ht,Fintype.expect_eq_sum_div_card,Fintype.card_fin,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (m*m) : (0:ℝ) ≤ ((m*m : ℕ) : ℝ)),mul_div_cancel₀ _ (by positivity : ((m*m : ℕ) : ℝ) ≠ 0)]
  congr 1
  rw [Finset.sum_fin_eq_sum_range,← Finset.sum_range_sub' F (m*m)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def width (k : ℕ) := (k+1)^5

theorem fits (k : ℕ) : cubic k ≤ width k :=
  Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5)

def pairing (k : ℕ) : Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k) :=
  finSumFinEquiv.trans (finCongr (by rw [size_eq,width,two_mul]))

def outside (k : ℕ) : Fin (width k - cubic k) ⊕ Fin (width k) ≃ Fin (dimension k - cubic k) :=
  finSumFinEquiv.trans (finCongr (by
    have h := fits k
    rw [size_eq,two_mul]
    unfold width at h ⊢
    omega))

theorem room (k : ℕ) (hk : 1 ≤ k) : 3*(cubic k+k) ≤ width k := by
  unfold width cubic
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  ring_nf
  omega

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (E : ∀ k, Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        restoration (E k) (outside k) (native k) (publicSamples k) (fits k) (fresh k) (D k)|) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hε hε) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  apply ENNReal.ofReal_le_ofReal
  apply bound _ _ _ _ _ _ _ (room k hk)
  intro u x t
  exact h k _ (hd k) u (fun _ ↦ x) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

theorem one_step {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (E : ∀ k, Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        (((width k * width k : ℕ) : ℝ) *
          single (E k) (outside k) (native k) (publicSamples k) (fits k) (fresh k) (D k))|) := by
  have h := approximation hl D hd E
  refine negligible_of_le ?_ h
  intro k
  rw [telescope _ _ _ _ _ _ _ (by unfold width; positivity)]

theorem security {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (E : ∀ k, Fin (width k) ⊕ Fin (width k) ≃ Fin (dimension k))
    (hs : negligible (fun k ↦ ENNReal.ofReal
      (single (E k) (outside k) (native k) (publicSamples k) (fits k) (fresh k) (D k)))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (((width k * width k : ℕ) : ℝ) *
      single (E k) (outside k) (native k) (publicSamples k) (fits k) (fresh k) (D k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hs
      ((Polynomial.X+1)^5 * (Polynomial.X+1)^5))
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    simp [width]
  refine negligible_of_le ?_ (negligible_ofReal_add (one_step hl D hd E) ht)
  intro k
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Balance
