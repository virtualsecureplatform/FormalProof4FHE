import FormalProof4FHE.LWE.GSWOneCircularTensorSystematic

/-! # Polynomial modulus for the public relation search -/

open Matrix
open scoped Classical BigOperators ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Divisor
open Remix Frame.Uniform Assemble

variable {q d n m : ℕ} [NeZero q] [NeZero d] (h : d ∣ q)

def project (n m : ℕ) : Pair q n m →+ Pair d n m where
  toFun K := (K.1.map (ZMod.castHom h (ZMod d)), K.2.map (ZMod.castHom h (ZMod d)))
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> exact map_add (ZMod.castHom h (ZMod d)) _ _

omit [NeZero q] in
theorem onto (n m : ℕ) : Function.Surjective (project h n m) := by
  intro K
  let g := fun z : ZMod d ↦ (z.val : ZMod q)
  refine ⟨(K.1.map g,K.2.map g), ?_⟩
  ext <;> simp only [project,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.map_apply,g,map_natCast,ZMod.natCast_zmod_val]

omit [NeZero d] in
theorem kill (z : ZMod q) (hz : ZMod.castHom h (ZMod d) z = 0) :
    ((q/d:ℕ) : ZMod q) * z = 0 := by
  rw [← ZMod.natCast_zmod_val z, map_natCast] at hz
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨a,by rw [ha,← mul_assoc,Nat.div_mul_cancel h]⟩

omit [NeZero d] in
theorem scale_valid (K : Pair q n m) (H : Rect m m)
    (hv : valid (project h n m K).1 (project h n m K).2 H) :
    valid K.1 K.2 ((q/d) • H) := by
  let f := ZMod.castHom h (ZMod d)
  let W := K.1 * H.map (Int.castRingHom (ZMod q)) * K.2ᵀ
  have hw : W.map f = 0 := by
    have hh : (H.map (Int.castRingHom (ZMod q))).map f =
        H.map (Int.castRingHom (ZMod d)) := by
      ext i j
      simp [f]
    unfold W
    rw [Matrix.map_mul,Matrix.map_mul,hh]
    exact hv
  have he : ((q/d) • H).map (Int.castRingHom (ZMod q)) =
      ((q/d : ℕ) : ZMod q) • H.map (Int.castRingHom (ZMod q)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom]
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, smul_eq_mul]
  unfold valid
  rw [he, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  exact kill h (W i j) (congrArg (fun U ↦ U i j) hw)

def liftSolver (F : Solver d n m) : Solver q n m :=
  fun K ↦ (q/d) • F (project h n m K)

theorem scaled (F : Solver d n m) (K : Pair q n m) (L : ℕ)
    (hh : hit (project h n m K) (F (project h n m K)) L) :
    hit K (liftSolver h F K) (q/d * L) := by
  have hp : 0 < q/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) h) (NeZero.pos d)
  refine ⟨?_,scale_valid h K _ hh.2.1,?_⟩
  · intro he
    apply hh.1
    ext i j
    have ht := congrArg (fun Z : Rect m m ↦ Z i j) he
    simp only [liftSolver,Matrix.smul_apply,nsmul_eq_mul, Matrix.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hp.ne')
  · have hb := Nat.mul_le_mul_left (q/d) hh.2.2
    simpa only [mass,liftSolver, Matrix.smul_apply,nsmul_eq_mul,Int.natAbs_mul,
      Int.natAbs_natCast, Finset.mul_sum] using hb

theorem frequency (F : Solver d n m) (L P : ℕ) (hf : frequent F L P) :
    frequent (liftSolver h F) (q/d * L) P := by
  let e := Leading.split (project h n m) (onto h n m)
  let S := Finset.univ.filter fun K ↦ hit K (F K) L
  let T := Finset.univ.filter fun K ↦ hit K (liftSolver h F K) (q/d * L)
  have hb : S.card * Fintype.card (project h n m).ker ≤ T.card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,scaled h F _ L ?_⟩
    have he : project h n m (e.symm p) = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
    rw [he]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  rw [frequent,Fintype.card_congr e,Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ hf).trans
    ((le_of_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ hb))

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

variable (M B : Polynomial ℕ)

noncomputable def overhead : Polynomial ℕ :=
  let t : Polynomial ℕ := Polynomial.X + 1
  let w := widthPoly
  let b := 2 * (w*M*2*(w+2)+1) + (w+2)
  (2 * IntervalCover.poly)^4 * (w*w*(w*(w*(b*b))) * (t^4 * t^4) + 1 + 2*t^5)

noncomputable def need : Polynomial ℕ := overhead M * (B+1) + 2

noncomputable def exponent (k : ℕ) :=
  min (scale k ^ 2) (Nat.clog 2 ((need M B).eval k))

noncomputable def small (k : ℕ) := 2 ^ exponent M B k

instance (k : ℕ) : NeZero (small M B k) := ⟨by unfold small; positivity⟩

theorem divisor (k : ℕ) : small M B k ∣ modulus k := by
  unfold small exponent modulus
  exact pow_dvd_pow _ (min_le_left _ _)

theorem positive (k : ℕ) : 0 < exponent M B k := by
  have he : 1 < (need M B).eval k := by
    rw [need,Polynomial.eval_add,Polynomial.eval_ofNat]
    omega
  exact lt_min (by unfold scale; positivity) (Nat.clog_pos (by decide) he)

theorem polynomial (k : ℕ) : small M B k ≤ 2 * (need M B).eval k := by
  have he : 1 < (need M B).eval k := by
    rw [need,Polynomial.eval_add,Polynomial.eval_ofNat]
    omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ?_
  have hp := Nat.clog_pos (by decide : 1 < 2) he
  have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) he
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp,pow_succ']
  exact Nat.mul_le_mul_left _ ht.le

theorem large : ∀ᶠ k in Filter.atTop, (need M B).eval k ≤ small M B k := by
  filter_upwards [eventually_polynomial_lt (need M B)] with k hk
  unfold small exponent
  rcases min_choice (scale k ^ 2) (Nat.clog 2 ((need M B).eval k)) with h|h <;> rw [h]
  · exact hk.le.trans (Nat.pow_le_pow_right (by decide) (by unfold scale; nlinarith))
  · exact Nat.le_pow_clog (by decide) _

noncomputable def cap (k : ℕ) := modulus k / small M B k * B.eval k

variable (P : Polynomial ℕ)
  (F : ∀ k, Solver (small M B k) (dimension k) (M.eval k))

noncomputable def liftedAt (k : ℕ) := liftSolver (divisor M B k) (F k)

theorem fits_at : ∀ᶠ k in Filter.atTop,
    Assemble.fits (searchAt M P (liftedAt M B F) (cap M B)) k := by
  filter_upwards [eventually_ready,large M B] with k hk hl
  let a := modulus k / small M B k
  let v := 2 * halfSide (width k) (M.eval k) + (width k+2)
  let r := width k
  let u := r*r*(r*(r*(v*v))) * (narrowPrecision k * narrowPrecision k) + 1 + dimension k
  let g := ((2 * IntervalCover.poly)^4).eval k
  have he : (need M B).eval k = g*u*(B.eval k+1)+2 := by
    simp only [need,overhead,g,u,r,v,halfSide,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,
      width_eval,narrowPrecision,dim_eq,scale]
  rw [he] at hl
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (divisor M B k)) (NeZero.pos _)
  have hu : a*(B.eval k+1)*u ≤ precision k := by
    have hg : 0 < g := Nat.pos_of_mul_pos_right (lt_of_lt_of_le
      (NeZero.pos (modulus k)) (polynomial_accuracy hk))
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      _ = a*(g*u*(B.eval k+1)) := by ring
      _ ≤ a*small M B k := Nat.mul_le_mul_left _ (by omega)
      _ = modulus k := Nat.div_mul_cancel (divisor M B k)
      _ ≤ _ := polynomial_accuracy hk
  refine le_trans ?_ hu
  change r*r*(r*(r*(v*v*(a*B.eval k)))) * (narrowPrecision k * narrowPrecision k) +
      1 + dimension k ≤ _
  have hb : 1 ≤ a*(B.eval k+1) := by exact Nat.succ_le_of_lt (by positivity)
  unfold u
  nlinarith [Nat.mul_le_mul_right (dimension k) hb, Nat.zero_le
    (a * r*r*(r*(r*(v*v))) * (narrowPrecision k * narrowPrecision k))]

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, frequent (F k) (B.eval k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (searchAt M P (liftedAt M B F) (cap M B))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Frame.Uniform.circular_at M P (liftedAt M B F) (cap M B) D (fits_at M B P F) ?_ hz hc
  filter_upwards [hp] with k h
  exact frequency (divisor M B k) (F k) _ _ h

open Systematic

noncomputable def aux (k : ℕ) := small (dimPoly+M) B k

instance auxNe (k : ℕ) : NeZero (aux M B k) := by unfold aux; infer_instance

variable (G : ∀ k, Pair (aux M B k) (dimension k) (M.eval k) → Proposal (dimension k) (M.eval k))

noncomputable def solverAt (k : ℕ) :
    Solver (small (dimPoly+M) B k) (dimension k) ((dimPoly+M).eval k) :=
  resize (by rw [Polynomial.eval_add,dim_eval]) (Systematic.solve (G k))

theorem approximate (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, many (G k) (B.eval k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (searchAt (dimPoly+M) (penalty P) (liftedAt (dimPoly+M) B (solverAt M B G))
              (cap (dimPoly+M) B))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Divisor.circular (dimPoly+M) B (penalty P) (solverAt M B G) D ?_ hz hc
  filter_upwards [hp] with k h
  simp only [penalty,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,dim_eval]
  apply resized
  exact padding _ (d := exponent (dimPoly+M) B k) rfl (positive _ _ _) _ _ h

omit [NeZero q] [NeZero d] in
theorem difference_size (R : ℕ) (X Y : Rect n n) (hx : X ∈ box n n (R+1))
    (hy : Y ∈ box n n (R+1)) : size (X-Y) ≤ n*n*R := by
  refine le_trans (b := ∑ _ : Fin n, ∑ _ : Fin n, R) ?_ (by simp [mul_assoc])
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have := (in_box _ _).mp hx i j
  have := (in_box _ _).mp hy i j
  rw [Matrix.sub_apply]
  omega

omit [NeZero d] in
theorem witness (K : Pair q n n) (hn : 0 < n) (R : ℕ) (hq : q < (R+1)^2) :
    ∃ p : Proposal n n, p.z = 0 ∧ residual K p = 0 ∧ Systematic.good K p (2*n*n*R) := by
  let f (p : Draw n n) := K.1 * castM q p.2 + castM q p.1 * K.2ᵀ
  have hc : (Finset.univ : Finset (Leading.Sq q n)).card < (pool n n (R+1)).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin,
      Nat.card_eq_fintype_card,ZMod.card,pool,Finset.card_product,box_card,← mul_pow,← sq (R+1)]
    exact Nat.pow_lt_pow_left hq (by positivity)
  obtain ⟨u,hu,v,hv,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    hc (f := f) (fun _ _ ↦ Finset.mem_univ _)
  let p : Proposal n n := ⟨u.1-v.1,u.2-v.2,0⟩
  have hs (X Y : Rect n n) : castM q (X-Y) = castM q X - castM q Y := by
    ext i j
    simp [castM]
  have hz : castM q (0 : Rect n n) = 0 := by ext i j; simp [castM]
  have heq : value K.1 K.2 p.x p.y p.z = 0 := by
    simp only [value,p,hz,Matrix.mul_zero,add_zero,hs,Matrix.mul_sub,Matrix.sub_mul]
    unfold f at he
    rw [sub_add_sub_comm,he,sub_self]
  have hr : residual K p = 0 := by
    rw [Systematic.residual,heq,neg_zero]
    ext i j
    have ht := NeZero.pos q
    simpa using (LatticeCrypto.centeredRepr_intCast_eq (q := q) (0:ℤ) (by omega) (by omega))
  refine ⟨p,rfl,hr,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1))
  · obtain ⟨hu1,hu2⟩ := Finset.mem_product.mp hu
    obtain ⟨hv1,hv2⟩ := Finset.mem_product.mp hv
    have h0 : size (0 : Rect n n) = 0 := by simp [size]
    rw [Systematic.cost,hr,h0,zero_add]
    simp only [p,add_zero]
    exact (Nat.add_le_add (difference_size R _ _ hu1 hv1)
      (difference_size R _ _ hu2 hv2)).trans (le_of_eq (by ring))

noncomputable def radius : Polynomial ℕ :=
  4 * overhead (dimPoly+dimPoly) * (2*dimPoly*dimPoly + 1) + 8

noncomputable def allowance : Polynomial ℕ := 2*dimPoly*dimPoly*radius

theorem every (k : ℕ) (K : Pair (aux dimPoly allowance k) (dimension k) (dimension k)) :
    ∃ p : Proposal (dimension k) (dimension k), p.z = 0 ∧ residual K p = 0 ∧
      Systematic.good K p (allowance.eval k) := by
  have he : allowance.eval k = 2*dimension k*dimension k*radius.eval k := by
    simp only [allowance,Polynomial.eval_mul,Polynomial.eval_ofNat,dim_eval]
  rw [he]
  refine witness K (by rw [dim_eq]; unfold scale; positivity) _ ?_
  refine lt_of_le_of_lt (polynomial _ _ _) ?_
  rw [need,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_ofNat,he]
  let b := (overhead (dimPoly+dimPoly)).eval k
  let z := 2*dimension k*dimension k
  have hr : radius.eval k = 4*b*(z+1)+8 := by
    simp only [radius,b,z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_ofNat,dim_eval]
  change 2*(b*(z*radius.eval k+1)+2) < _
  rw [hr]
  ring_nf
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Divisor
