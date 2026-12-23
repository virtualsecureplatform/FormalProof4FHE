import FormalProof4FHE.LWE.GSWOneCircularTensorFrame

/-! # Lifting one relation on two remixed batches of helper masks -/

open Matrix
open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Remix
open Recycle Carry Fraction

abbrev Rect (r m : ℕ) := Matrix (Fin r) (Fin m) ℤ

variable {q n r m : ℕ} [NeZero q] (A : Recycle.Table (Vec q n) r)

def combine (X : Rect r m) := rows A * X.map (Int.castRingHom (ZMod q))

def lifted (X Y : Rect r m) (H : Rect m m) := X * H * Yᵀ

def valid (C D : Matrix (Fin n) (Fin m) (ZMod q)) (H : Rect m m) :=
  C * H.map (Int.castRingHom (ZMod q)) * Dᵀ = 0

omit [NeZero q] in
theorem preserves (X Y : Rect r m) (H : Rect m m)
    (h : valid (combine A X) (combine A Y) H) (i j : Fin n) :
    imageAt A (fun t ↦ lifted X Y H t.1 t.2) i j = 0 := by
  have he : rows A * (lifted X Y H).map (Int.castRingHom (ZMod q)) * (rows A)ᵀ = 0 := by
    unfold valid combine at h
    simp only [Matrix.transpose_mul, Matrix.mul_assoc] at h
    simp only [lifted, Matrix.map_mul,
      Matrix.mul_assoc]
    exact h
  rw [imageAt, Fintype.sum_prod_type, Finset.sum_comm]
  have ht := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod q) ↦ M i j) he
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.zero_apply, Int.coe_castRingHom] at ht
  refine Eq.trans ?_ ht
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    change _ = A a i * _ * A b j
    ring

def Small (x : Fin r → ℤ) := ∀ a, 0 ≤ x a ∧ x a ≤ (r:ℤ) + 2

def zeroDir (x : Fin r → ℤ) := ∀ i, ∑ a, (x a : ZMod q) * A a i = 0

theorem direction (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (f : Fin r → ℤ) (hf : ∃ t, f t ≠ 0) :
    ∃ x, Small x ∧ zeroDir A x ∧ ∑ a, x a * f a ≠ 0 := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun a ↦ (f a).natAbs)
    ⟨t,Finset.mem_univ _⟩
  let d := (r:ℤ)+1
  obtain ⟨b,hb⟩ := ha (fun i ↦ -((d:ZMod q) * A p i))
  let x : Fin r → ℤ := fun a ↦ (if a = p then d else 0) + bit b a
  refine ⟨x, ?_, ?_, ?_⟩
  · intro a
    unfold x d bit
    split <;> split <;> omega
  · intro i
    have he := congrFun hb i
    rw [← linear_cast] at he
    simp only [linearLift, Int.cast_sum, Int.cast_mul, cast_lift] at he
    simp only [x, Int.cast_add, apply_ite Int.cast, Int.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, he, add_neg_cancel]
  · intro h
    simp only [x, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    have hbnd : (∑ a, bit b a * f a).natAbs ≤ r * (f p).natAbs := by
      refine (Int.natAbs_sum_le _ _).trans (le_trans (b := ∑ _ : Fin r, (f p).natAbs)
        (Finset.sum_le_sum fun a _ ↦ ?_) (by simp))
      cases e : b a <;> simp [bit,e,hp a (Finset.mem_univ _)]
    have he := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left h)
    rw [Int.natAbs_mul, Int.natAbs_neg, show d.natAbs = r+1 by unfold d; omega] at he
    have := hp t (Finset.mem_univ _)
    rw [Nat.add_mul, one_mul] at he
    omega

def shift (x : Fin r → ℤ) (b : Fin m) : Rect r m :=
  Matrix.of fun a c ↦ if c = b then x a else 0

omit [NeZero q] in
theorem fixed (X : Rect r m) {x : Fin r → ℤ} (hx : zeroDir A x) (b : Fin m) :
    combine A (X + shift x b) = combine A X := by
  ext i c
  simp only [combine, Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply,
    Int.coe_castRingHom, Int.cast_add, mul_add, Finset.sum_add_distrib]
  by_cases h : c = b
  · simp only [shift, Matrix.of_apply, ite_eq_left h, add_eq_left]
    exact (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _).trans (hx i)
  · simp [shift,h]

def score (J Z : Rect r r) := ∑ i, ∑ j, Z i j * J i j

theorem score_add (J U V : Rect r r) :
    score J (U+V) = score J U + score J V := by
  simp only [score, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem exposed (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (J : Rect r r) (hj : J ≠ 0) (H : Rect m m) (hh : H ≠ 0) :
    ∃ U V : Rect r m, (∀ X, combine A (X+U) = combine A X) ∧
      (∀ Y, combine A (Y+V) = combine A Y) ∧
      (∀ i j, 0 ≤ U i j ∧ U i j ≤ (r:ℤ)+2) ∧
      (∀ i j, 0 ≤ V i j ∧ V i j ≤ (r:ℤ)+2) ∧
      score J (lifted U V H) ≠ 0 := by
  have nz {d : ℕ} (M : Rect d d) (h : M ≠ 0) : ∃ i j, M i j ≠ 0 := by
    by_contra! he
    exact h (Matrix.ext fun i j ↦ he i j)
  obtain ⟨a,b,hab⟩ := nz H hh
  obtain ⟨u,v,huv⟩ := nz J hj
  obtain ⟨y,hy,ky,sy⟩ := direction A ha (J u) ⟨v,huv⟩
  obtain ⟨x,hx,kx,sx⟩ := direction A ha (fun i ↦ ∑ j, y j * J i j) ⟨u,sy⟩
  refine ⟨shift x a,shift y b,fun X ↦ fixed A X kx a,fun Y ↦ fixed A Y ky b,?_,?_,?_⟩
  · intro i j
    simp only [shift, Matrix.of_apply]
    split
    · exact hx i
    · omega
  · intro i j
    simp only [shift, Matrix.of_apply]
    split
    · exact hy i
    · omega
  · refine ne_of_eq_of_ne ?_ (mul_ne_zero hab sx)
    simp only [score, lifted, shift, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem corners (J : Rect r r) (X Y U V : Rect r m) (H : Rect m m)
    (h : score J (lifted U V H) ≠ 0) :
    ∃ b c : Bool, score J (lifted (X + if b then U else 0)
      (Y + if c then V else 0) H) ≠ 0 := by
  by_contra! hn
  have h1 := hn false false
  have h2 := hn true false
  have h3 := hn false true
  have h4 := hn true true
  simp [lifted, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, score_add] at h1 h2 h3 h4
  unfold lifted at h
  omega

abbrev Mask (q n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)
abbrev Draw (r m : ℕ) := Rect r m × Rect r m

def key (p : Draw r m) := (combine A p.1, combine A p.2)

def mass (H : Rect m m) := ∑ i, ∑ j, (H i j).natAbs

def hit (K : Mask q n m × Mask q n m) (H : Rect m m) (L : ℕ) :=
  H ≠ 0 ∧ valid K.1 K.2 H ∧ mass H ≤ L

def result (p : Draw r m) (H : Rect m m) := lifted p.1 p.2 H

open scoped Classical

omit [NeZero q] in
theorem bound (X Y : Rect r m) (H : Rect m m) (B : ℕ)
    (hx : ∀ i j, (X i j).natAbs ≤ B) (hy : ∀ i j, (Y i j).natAbs ≤ B) :
    mass (lifted X Y H) ≤ r * (r * (B * B * mass H)) := by
  have he (i j : Fin r) : (lifted X Y H i j).natAbs ≤ B * B * mass H := by
    simp only [lifted, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mass, Finset.mul_sum]
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
      (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
    simp only [Int.natAbs_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (hx i a)) (hy j b)).trans
      (le_of_eq (by ring))
  unfold mass
  exact le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ he i j) (by simp [mass])

/-- For any algorithm depending on the two remixed batches, keep a quarter
of its hits in the larger box while avoiding a specified hyperplane. -/
theorem escape (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (J : Rect r r) (hj : J ≠ 0) (L : ℕ)
    (F : Mask q n m × Mask q n m → Rect m m)
    (S T : Finset (Rect r m))
    (ht : ∀ X ∈ S, ∀ U : Rect r m, (∀ i j, 0 ≤ U i j ∧ U i j ≤ (r:ℤ)+2) → X+U ∈ T) :
    ((S ×ˢ S).filter fun p ↦ hit (key A p) (F (key A p)) L).card ≤
      4 * ((T ×ˢ T).filter fun p ↦ hit (key A p) (F (key A p)) L ∧
        score J (result p (F (key A p))) ≠ 0).card := by
  let src := (S ×ˢ S).filter fun p ↦ hit (key A p) (F (key A p)) L
  let dst := (T ×ˢ T).filter fun p ↦ hit (key A p) (F (key A p)) L ∧
    score J (result p (F (key A p))) ≠ 0
  let K := {k // hit k (F k) L}
  choose U V hu hv su sv hn using fun k : K ↦ exposed A ha J hj (F k.val) k.property.1
  let g (p : ↥src) : K := ⟨key A p.val, (Finset.mem_filter.mp p.property).2⟩
  choose b c hbc using fun p : ↥src ↦
    corners J p.val.1 p.val.2 (U (g p)) (V (g p)) (F (g p).val) (hn (g p))
  let out (p : ↥src) : Draw r m :=
    (p.val.1 + if b p then U (g p) else 0, p.val.2 + if c p then V (g p) else 0)
  have same (p : ↥src) : key A (out p) = (g p).val := by
    change key A (out p) = key A p.val
    unfold key out
    simp only
    split_ifs <;> simp [hu,hv]
  have mem (p : ↥src) : out p ∈ dst := by
    have hh := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht _ hh.1 _ ?_,ht _ hh.2 _ ?_⟩,?_⟩
    · split
      · exact su _
      · intro i j; simp; omega
    · split
      · exact sv _
      · intro i j; simp; omega
    · rw [same]
      exact ⟨(g p).property,hbc p⟩
  let f (p : ↥src) : (Bool × Bool) × ↥dst := ((b p,c p),⟨out p,mem p⟩)
  have inj : Function.Injective f := by
    intro p z he
    have hb : b p = b z := congrArg (fun w ↦ w.1.1) he
    have hc : c p = c z := congrArg (fun w ↦ w.1.2) he
    have ho : out p = out z := congrArg (fun w ↦ w.2.val) he
    have hg : g p = g z := Subtype.ext (by rw [← same, ← same, ho])
    apply Subtype.ext
    simp only [out,hg,hb,hc,Prod.mk.injEq,add_left_inj] at ho
    exact Prod.ext ho.1 ho.2
  simpa [src,dst,show 2 * 2 = 4 by decide] using Fintype.card_le_of_injective f inj

def entries (B : ℕ) (x : Fin r → Fin m → Fin B) : Rect r m :=
  Matrix.of fun i j ↦ ((x i j).val : ℤ)

def box (r m B : ℕ) : Finset (Rect r m) :=
  Finset.univ.image (entries (r := r) (m := m) B)

theorem box_card (B : ℕ) : (box r m B).card = B^(r*m) := by
  have hi : Function.Injective (entries (r := r) (m := m) B) := by
    intro x y h
    funext i j
    have he := congrArg (fun M : Rect r m ↦ M i j) h
    simp only [entries, Matrix.of_apply, Int.natCast_inj] at he
    exact Fin.ext he
  simp [box, Finset.card_image_of_injective _ hi, pow_mul, mul_comm r m]

theorem in_box (B : ℕ) (X : Rect r m) : X ∈ box r m B ↔
    ∀ i j, 0 ≤ X i j ∧ X i j < (B:ℤ) := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    intro i j
    simp only [entries, Matrix.of_apply]
    exact ⟨by omega, by exact_mod_cast (x i j).isLt⟩
  · intro h
    let x : Fin r → Fin m → Fin B := fun i j ↦ ⟨(X i j).toNat, by have := h i j; omega⟩
    refine Finset.mem_image.mpr ⟨x,Finset.mem_univ _,?_⟩
    ext i j
    simpa [entries,x] using (h i j).1

theorem expand (s d a : ℕ) (hs : 2 * a * d ≤ s) :
    (s+d)^a ≤ 2*s^a := by
  by_cases hz : s+d = 0
  · have h : s+d = s := by omega
    rw [h]
    omega
  have ht : 0 < (s:ℝ)+d := by exact_mod_cast (show 0 < s+d by omega)
  have he : 2 * (a:ℝ) * d ≤ s := by exact_mod_cast hs
  have hl : -2 ≤ -((d:ℝ)/((s:ℝ)+d)) := by
    rw [le_neg,div_le_iff₀ ht]
    linarith
  have hp := one_add_mul_le_pow hl a
  rw [show (1:ℝ) + -(d / ((s:ℝ)+d)) = s / ((s:ℝ)+d) by field_simp; ring,
    div_pow] at hp
  have hu : (1:ℝ)/2 ≤ 1 + (a:ℝ) * -(d / ((s:ℝ)+d)) := by
    field_simp
    linarith
  have h := (le_div_iff₀ (pow_pos ht a)).mp (hu.trans hp)
  exact_mod_cast (show ((s:ℝ)+d)^a ≤ 2*(s:ℝ)^a by linarith)

theorem box_escape (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (J : Rect r r) (hj : J ≠ 0) (L s : ℕ) (hs : 2 * (r*m*2) * (r+2) ≤ s)
    (F : Mask q n m × Mask q n m → Rect m m) :
    let S := box r m s
    let T := box r m (s+(r+2))
    ((S ×ˢ S).filter fun p ↦ hit (key A p) (F (key A p)) L).card * (T ×ˢ T).card ≤
      8 * ((T ×ˢ T).filter fun p ↦ hit (key A p) (F (key A p)) L ∧
        score J (result p (F (key A p))) ≠ 0).card * (S ×ˢ S).card := by
  intro S T
  have hu : (T ×ˢ T).card ≤ 2 * (S ×ˢ S).card := by
    simp only [S,T,Finset.card_product,box_card,← sq,← pow_mul]
    exact expand _ _ _ hs
  have he := escape A ha J hj L F S T (by
    intro X hx U hU
    apply (in_box _ _).mpr
    intro i j
    have := (in_box _ _).mp hx i j
    have := hU i j
    rw [Matrix.add_apply]
    omega)
  exact (Nat.mul_le_mul he hu).trans (le_of_eq (by ring))

theorem outside (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (F : Mask q n m × Mask q n m → Rect m m) (L s : ℕ)
    (p : Draw r m) (hp : p ∈ box r m s ×ˢ box r m s)
    (hh : hit (key A p) (F (key A p)) L)
    (J : Rect r r) (hj : J ≠ 0) :
    ∃ Z : Rect r r, (∀ i j, imageAt A (fun t ↦ Z t.1 t.2) i j = 0) ∧
      mass Z ≤ r * (r * ((s+(r+2)) * (s+(r+2)) * L)) ∧ score J Z ≠ 0 := by
  let T := box r m (s+(r+2))
  have he := escape A ha J hj L F (box r m s) T (by
    intro X hx U hU
    apply (in_box _ _).mpr
    intro i j
    have := (in_box _ _).mp hx i j
    have := hU i j
    rw [Matrix.add_apply]
    omega)
  have hs := lt_of_lt_of_le (Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hh⟩⟩) he
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hs)
  obtain ⟨hz',hh',hne⟩ := Finset.mem_filter.mp hz
  have hb (X : Rect r m) (hx : X ∈ T) (i j) : (X i j).natAbs ≤ s+(r+2) := by
    have := (in_box _ _).mp hx i j
    omega
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz'
  exact ⟨_, preserves A z.1 z.2 _ hh'.2.1,
    (bound _ _ _ _ (hb _ hx) (hb _ hy)).trans (by
      gcongr
      exact hh'.2.2), hne⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Remix
