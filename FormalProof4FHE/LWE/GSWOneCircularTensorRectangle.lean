import FormalProof4FHE.LWE.GSWOneCircularTensorUniform
import FormalProof4FHE.TFHE.GadgetDigitUniformity

/-! # Public relation search via grouped rectangle sums -/

open Matrix
open scoped Classical BigOperators ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Rectangle
open Remix Frame.Uniform Assemble
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open TFHE.Gadget.Base

variable {N m b : ℕ}

abbrev Select (N m : ℕ) := Matrix (Fin N) (Fin m) (Fin 2)
abbrev Input (N m : ℕ) := Select N m × Select N m
abbrev Board (m b : ℕ) := Matrix (Fin m) (Fin m) (Fin (b+1))
abbrev Output (m b : ℕ) := Board m b × Board m b

def view (K : Input N m) (U : Board m b) :=
  K.1.map Fin.val * U.map Fin.val * (K.2.map Fin.val)ᵀ


def diff (O : Output m b) : Rect m m :=
  O.1.map (fun i ↦ (i.val : ℤ)) - O.2.map (fun i ↦ (i.val : ℤ))

theorem nonzero (O : Output m b) (h : O.1 ≠ O.2) : diff O ≠ 0 := by
  intro he
  apply h
  ext i j
  exact Int.ofNat_inj.mp (congrArg (fun W : Rect m m ↦ W i j) (sub_eq_zero.mp he))

theorem bound (O : Output m b) : mass (diff O) ≤ m*m*b := by
  refine le_trans (b := ∑ _ : Fin m, ∑ _ : Fin m, b) ?_ (by simp [mul_assoc])
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    simp only [diff,Matrix.sub_apply,Matrix.map_apply]
    have := (O.1 i j).isLt
    have := (O.2 i j).isLt
    omega

theorem count_le (K : Input N m) (U : Board m b) (i j : Fin N) :
    view K U i j ≤ m*m*b := by
  simp only [view, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine le_trans (b := ∑ _ : Fin m, ∑ _ : Fin m, b) ?_ (by simp [mul_assoc])
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  simpa using Nat.mul_le_mul (Nat.mul_le_mul (show (K.1 i c).val ≤ 1 from
    Nat.le_of_lt_succ (K.1 i c).isLt) (Nat.le_of_lt_succ (U c a).isLt))
      (Nat.le_of_lt_succ (K.2 j a).isLt)

abbrev height (k : ℕ) := dimension k * scale k ^ 2

def unpack (k : ℕ) (C : Mask (modulus k) (dimension k) m) : Select (height k) m :=
  Matrix.of fun a j ↦
    let t : Fin (dimension k) × Fin (scale k ^ 2) := finProdFinEquiv.symm a
    digitVector (native k) (C t.1 j) t.2

def weights (k : ℕ) : Mask (modulus k) (dimension k) (height k) :=
  Matrix.of fun i a ↦
    let t : Fin (dimension k) × Fin (scale k ^ 2) := finProdFinEquiv.symm a
    if t.1 = i then gadget (native k) t.2 else 0

theorem rebuild (k : ℕ) (C : Mask (modulus k) (dimension k) m) :
    weights k * ((unpack k C).map Fin.val).map (Nat.castRingHom (ZMod (modulus k))) = C := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m := dimension k) (n := scale k ^ 2))]
  simp only [Fintype.sum_prod_type,weights,Matrix.of_apply,Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,Matrix.map_apply,Nat.coe_castRingHom]
    rw [← recompose (native k) (C i j)]
    unfold TFHE.Gadget.recompose
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm]
    have he (a : Fin (height k)) :
        (unpack k C a j).val = natDigit (native k) (C ((finProdFinEquiv (m := dimension k) (n := scale k ^ 2)).symm a).1 j) ((finProdFinEquiv (m := dimension k) (n := scale k ^ 2)).symm a).2 := rfl
    rw [he,Equiv.symm_apply_apply]
    rfl
  · intro a _ ha
    simp [ha]
  · simp

theorem uniform (k m : ℕ) : Function.Bijective
    (unpack (m := m) k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro C D he
    exact (rebuild k C).symm.trans (by rw [he,rebuild])
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card, Matrix.card_matrix,
      Matrix.card_matrix, Nat.card_eq_fintype_card, ZMod.card]
    simp only [Nat.card_fin,height,modulus,← pow_mul]
    ring_nf

def read (k : ℕ) (K : Pair (modulus k) (dimension k) m) : Input (height k) m :=
  (unpack k K.1,unpack k K.2)

theorem product (k : ℕ) (K : Pair (modulus k) (dimension k) m) (U : Board m b) :
    K.1 * (U.map Fin.val).map (Nat.castRingHom (ZMod (modulus k))) * K.2ᵀ =
      weights k * (view (read k K) U).map (Nat.castRingHom (ZMod (modulus k))) *
        (weights k)ᵀ := by
  let f := Nat.castRingHom (ZMod (modulus k))
  let A := ((unpack k K.1).map Fin.val).map f
  let B := ((unpack k K.2).map Fin.val).map f
  change K.1 * _ * K.2ᵀ = weights k *
    (((unpack k K.1).map Fin.val * U.map Fin.val * ((unpack k K.2).map Fin.val)ᵀ).map f) * _
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.transpose_map]
  change K.1 * _ * K.2ᵀ = weights k * (A * _ * Bᵀ) * _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [← rebuild k K.1, ← rebuild k K.2, Matrix.transpose_mul]
  simp only [A,B,f,Matrix.mul_assoc]

abbrev Level (k : ℕ) := Fin (scale k ^ 2)
abbrev Place (k : ℕ) := Fin (dimension k) × Fin (dimension k) × Level k
abbrev Grid (k : ℕ) := Matrix (Fin (height k)) (Fin (height k)) ℕ

def pos {k : ℕ} (i : Fin (dimension k)) (a : Level k) : Fin (height k) :=
  finProdFinEquiv (i,a)

def grouped (k : ℕ) (W : Grid k) (x : Place k) :=
  ∑ a : Level k, ∑ b : Level k,
    if a.val + b.val = x.2.2.val then W (pos x.1 a) (pos x.2.1 b) else 0

def sameCounts (k : ℕ) (K : Input (height k) m) (O : Output m b) :=
  O.1 ≠ O.2 ∧ grouped k (view K O.1) = grouped k (view K O.2)

theorem term (k : ℕ) (a b : Level k) (v : ℕ) :
    (∑ t : Level k, (2:ZMod (modulus k))^t.val *
      ((if a.val + b.val = t.val then v else 0 : ℕ) : ZMod (modulus k))) =
    gadget (native k) a * (v : ZMod (modulus k)) * gadget (native k) b := by
  change _ = (2:ZMod (modulus k))^a.val * v * 2^b.val
  rw [mul_right_comm, ← pow_add]
  by_cases h : a.val + b.val < scale k ^ 2
  · rw [Finset.sum_eq_single (⟨a.val+b.val,h⟩ : Level k)]
    · simp
    · intro t _ ht
      simp [show a.val+b.val ≠ t.val from fun e ↦ ht (Fin.ext e.symm)]
    · simp
  · have hz : (2:ZMod (modulus k))^(scale k ^ 2) = 0 := by
      have he := ZMod.natCast_self (modulus k)
      simpa only [modulus,Nat.cast_pow,Nat.cast_ofNat] using he
    rw [← Nat.add_sub_of_le (le_of_not_gt h),pow_add,hz,zero_mul,zero_mul]
    exact Finset.sum_eq_zero fun t _ ↦ by
      simp [Nat.add_sub_of_le (le_of_not_gt h),show a.val+b.val ≠ t.val by have := t.isLt; unfold Level at *; omega]

theorem evaluate (k : ℕ) (W : Grid k) (i j : Fin (dimension k)) :
    (weights k * W.map (Nat.castRingHom (ZMod (modulus k))) * (weights k)ᵀ) i j =
      ∑ t : Level k, (2:ZMod (modulus k))^t.val * grouped k W (i,j,t) := by
  let e := finProdFinEquiv (m := dimension k) (n := scale k ^ 2)
  rw [Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.mul_apply,Matrix.transpose_apply]
    have hw (a : Level k) : weights k j (e (j,a)) = gadget (native k) a := by
      simp only [weights,e,Matrix.of_apply,Equiv.symm_apply_apply,ite_true]
    simp only [hw]
    have he (b : Level k) :
        (∑ x, weights k i x * W.map (Nat.castRingHom (ZMod (modulus k))) x (e (j,b))) =
        ∑ a : Level k, gadget (native k) a * (W (pos i a) (pos j b) : ZMod (modulus k)) := by
      rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_eq_single i]
      · simp only [e,weights,pos,Matrix.of_apply,Equiv.symm_apply_apply,ite_true,Matrix.map_apply,Nat.coe_castRingHom]
      · intro x _ hx
        simp only [e,weights,Matrix.of_apply,Equiv.symm_apply_apply,hx,ite_false,zero_mul,Finset.sum_const_zero]
      · simp
    simp only [he,Finset.sum_mul,grouped,Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2,a]
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ (term k a b _).symm
  · intro x _ hx
    simp only [e,weights,Matrix.of_apply,Equiv.symm_apply_apply,hx,ite_false,Finset.sum_const_zero,Matrix.transpose_apply,mul_zero]
  · simp

theorem kernel (k : ℕ) (K : Pair (modulus k) (dimension k) m) (O : Output m b)
    (h : sameCounts k (read k K) O) : valid K.1 K.2 (diff O) := by
  let f := Nat.castRingHom (ZMod (modulus k))
  have he : (diff O).map (Int.castRingHom (ZMod (modulus k))) =
      (O.1.map Fin.val).map f - (O.2.map Fin.val).map f := by
    ext i j
    simp [diff,f]
  rw [valid,he,Matrix.mul_sub,Matrix.sub_mul,product,product,sub_eq_zero]
  ext i j
  rw [evaluate, evaluate,h.2]

def span (k : ℕ) := 2 * dimension k * scale k

def ceilingAt (k m b : ℕ) := scale k ^ 2 * (m*m*b)

theorem grouped_le (k : ℕ) (K : Input (height k) m) (U : Board m b) (x : Place k) :
    grouped k (view K U) x ≤ ceilingAt k m b := by
  refine le_trans (b := ∑ _ : Level k, m*m*b) ?_ (by simp [ceilingAt,Level])
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a.val ≤ x.2.2.val
  · let c : Level k := ⟨x.2.2.val-a.val,lt_of_le_of_lt (Nat.sub_le _ _) x.2.2.isLt⟩
    rw [Finset.sum_eq_single c]
    · split
      · exact count_le _ _ _ _
      · exact Nat.zero_le _
    · intro d _ hd
      have h : a.val+d.val ≠ x.2.2.val := fun he ↦ hd (Fin.ext (by dsimp [c]; omega))
      simp [h]
    · simp
  · have h (d : Level k) : a.val+d.val ≠ x.2.2.val := by omega
    simp [h]

abbrev Summary (k m b : ℕ) := Place k → Fin (ceilingAt k m b + 1)

def counts (k : ℕ) (K : Input (height k) m) (U : Board m b) : Summary k m b :=
  fun x ↦ ⟨grouped k (view K U) x,Nat.lt_succ_of_le (grouped_le k K U x)⟩

theorem margin (k : ℕ) :
    2^k * Fintype.card (Summary k (span k) (span k)) ≤
      Fintype.card (Board (span k) (span k)) := by
  have hd : 0 < dimension k := by rw [dim_eq]; unfold scale; positivity
  have hv : 0 < scale k := by unfold scale; omega
  have hs : 2 * scale k ^ 2 ≤ span k := by
    unfold span
    rw [dim_eq]
    have hh := Nat.pow_le_pow_right hv (show 2 ≤ 6 by decide)
    nlinarith
  have hu : 0 < span k := lt_of_lt_of_le (by positivity) hs
  rw [Fintype.card_fun, Fintype.card_fin]
  have he : Fintype.card (Board (span k) (span k)) = (span k+1)^(span k * span k) := by
    rw [← Nat.card_eq_fintype_card,Matrix.card_matrix]
    simp only [Nat.card_fin]
  rw [he,show span k * span k = 4 * Fintype.card (Place k) by
    simp only [span,Place,Level,Fintype.card_prod,Fintype.card_fin]; ring,
    pow_mul (span k + 1) 4]
  have hk : k ≤ Fintype.card (Place k) := by
    simp only [Place,Level,Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by unfold scale; nlinarith : k ≤ scale k ^ 2)
      ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_left _ hd))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  unfold ceilingAt
  nlinarith [Nat.mul_le_mul_right (span k * span k * span k) hs,
    Nat.zero_le (span k ^ 2),Nat.zero_le (span k ^ 3)]

theorem room (k : ℕ) (hk : 0 < k) :
    Fintype.card (Summary k (span k) (span k)) <
      Fintype.card (Board (span k) (span k)) := by
  have h : 1 < 2^k := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (by positivity) h) (margin k)

theorem exists_pair (k : ℕ) (hk : 0 < k) (K : Input (height k) (span k)) :
    ∃ O : Output (span k) (span k), sameCounts k K O := by
  obtain ⟨U,V,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (counts k K) (room k hk)
  exact ⟨(U,V),hne,funext fun x ↦ congrArg Fin.val (congrFun he x)⟩

def enough (k : ℕ) (F : Input (height k) m → Output m b) (P : ℕ) :=
  Fintype.card (Input (height k) m) ≤ P * (Finset.univ.filter fun K ↦ sameCounts k K (F K)).card

def solver (k : ℕ) (F : Input (height k) m → Output m b) :
    Solver (modulus k) (dimension k) m := fun K ↦ diff (F (read k K))

theorem transfer (k : ℕ) (F : Input (height k) m → Output m b) (P : ℕ)
    (hf : enough k F P) (hl : m*m*b ≤ 2^(k*k)) :
    frequent (solver k F) (2^(k*k)) P := by
  let u := Equiv.ofBijective _ (uniform k m)
  let e := Equiv.prodCongr u u
  have hr (K) : read k K = e K := rfl
  rw [frequent,Fintype.card_congr e]
  refine hf.trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro K hK
  have hs := (Finset.mem_filter.mp hK).2
  have he : sameCounts k (read k (e.symm K)) (F (read k (e.symm K))) := by
    rw [hr,e.apply_symm_apply]
    exact hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero _ he.1,kernel k _ _ he,
    (bound _).trans hl⟩

abbrev Method (k m b : ℕ) := Input (height k) m → Summary k m b → Board m b

variable {k : ℕ} (G : Method k m b)

def propose (U : Board m b) (K : Input (height k) m) : Output m b :=
  (U,G K (counts k K U))

def solves (K : Input (height k) m) (U : Board m b) :=
  counts k K (G K (counts k K U)) = counts k K U

def planted (p : ℕ) :=
  2 * Fintype.card (Input (height k) m) * Fintype.card (Board m b) ≤
    p * ∑ K, (Finset.univ.filter (solves G K)).card

theorem one (K : Input (height k) m) :
    (Finset.univ.filter (solves G K)).card ≤
      Fintype.card (Summary k m b) +
        (Finset.univ.filter fun U ↦ sameCounts k K (propose G U K)).card := by
  let fixed := Finset.univ.filter fun U ↦ G K (counts k K U) = U
  have hf : fixed.card ≤ Fintype.card (Summary k m b) := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (counts k K)
    · exact fun _ _ ↦ Finset.mem_univ _
    · intro U hu V hv he
      exact (Finset.mem_filter.mp hu).2.symm.trans
        ((congrArg (G K) he).trans (Finset.mem_filter.mp hv).2)
  refine le_trans ?_ (Nat.add_le_add_right hf _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro U h
  by_cases he : G K (counts k K U) = U
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  · have hh := (Finset.mem_filter.mp h).2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm he,
      funext fun x ↦ congrArg Fin.val (congrFun (show counts k K U =
        counts k K (G K (counts k K U)) from Eq.symm hh) x)⟩)

noncomputable def wins (U : Board m b) :=
  (Finset.univ.filter fun K ↦ sameCounts k K (propose G U K)).card

noncomputable def advice : Board m b :=
  (Finset.exists_max_image Finset.univ (wins G) Finset.univ_nonempty).choose

theorem fixed_table (p : ℕ) (hp : planted G p)
    (hs : p * Fintype.card (Summary k m b) ≤ Fintype.card (Board m b)) :
    enough k (propose G (advice G)) p := by
  let n := Fintype.card (Input (height k) m)
  let u := Fintype.card (Board m b)
  let v := Fintype.card (Summary k m b)
  have he : (∑ K, (Finset.univ.filter (solves G K)).card) ≤
      n * v + u * wins G (advice G) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun K _ ↦ one G K)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    apply Nat.add_le_add_left
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hm : ∀ U ∈ Finset.univ, wins G U ≤ wins G (advice G) :=
      (Finset.exists_max_image Finset.univ (wins G) Finset.univ_nonempty).choose_spec.2
    simpa only [wins,Finset.card_filter,Finset.sum_const,Finset.card_univ,smul_eq_mul,u]
      using Finset.sum_le_sum hm
  change n ≤ p * wins G (advice G)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u by unfold u; positivity)
  have hb : 2*n*u ≤ p*(n*v+u*wins G (advice G)) := hp.trans (Nat.mul_le_mul_left p he)
  change p*v ≤ u at hs
  nlinarith [Nat.mul_le_mul_left n hs]

open IntervalCover Security
open WeakCompiler (candidate)

variable (M B P : Polynomial ℕ)
    (F : ∀ k, Input (height k) (M.eval k) → Output (M.eval k) (B.eval k))

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, enough k (F k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (search M P (fun k ↦ solver k (F k)))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Frame.Uniform.circular M P (fun k ↦ solver k (F k)) D ?_ hz hc
  filter_upwards [hp,eventually_polynomial_lt (M*M*B)] with k h ht
  simp only [Polynomial.eval_mul] at ht
  exact transfer k (F k) _ h (ht.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_self k)))

noncomputable def widthAt : Polynomial ℕ := 4*(Polynomial.X+1)^6

theorem eval_width (k : ℕ) : widthAt.eval k = span k := by
  simp only [widthAt,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,span,dim_eq,scale]
  ring

variable (H : ∀ k, Method k (widthAt.eval k) (widthAt.eval k))

noncomputable def selected (k : ℕ) := propose (H k) (advice (H k))

theorem circular_of_counts (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, planted (H k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (search widthAt P (fun k ↦ solver k (selected H k)))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine circular widthAt widthAt P (selected H) D ?_ hz hc
  filter_upwards [hp,eventually_polynomial_lt P] with k h ht
  refine fixed_table (H k) _ h ?_
  rw [eval_width]
  exact (Nat.mul_le_mul_right _ ht.le).trans (margin k)

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Rectangle
