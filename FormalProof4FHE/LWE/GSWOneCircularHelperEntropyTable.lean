import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyTransfer
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstApproxSupport
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowGates
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniGates
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareLimit

/-! # A complete set of product equations from an ordinary fresh batch -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

open Mini
open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ) {l m : ℕ}
noncomputable def tableTest (h : LayoutFit k l m) (F : Observation l → System k) (b : ℕ) :
    Test l := fun s ↦ accepts k (fun _ ↦ liftBits k h s) b ∘ (trimRows k l ∘ F)

theorem table_gates (hk : 1 ≤ k) (h : LayoutFit k l m)
    (F : Observation l → System k) (b a : ℕ) (hf : computes k F a) :
    Fits l (tableTest k h F b) (a + (testCost 0).eval k) := by
  intro s
  have hg := accepts_gates k hk (fun _ ↦ liftBits k h s) 0
    (fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _)) b
  unfold computes at hf
  simpa only [tableTest,pull,Set.image_singleton] using! hf.series (hg.subst (trimRows k l ∘ F))

theorem table_card (h : LayoutFit k l m) (F : Observation l → System k) (b : ℕ)
    (X : Observation l) :
    (accepted (tableTest k h F b) X).card ≤
      (Worst.Approx.compatible k (trimRows k l (F X)) b).card := by
  apply Finset.card_le_card_of_injOn (liftBits k h)
  · intro s hs
    simpa only [Finset.mem_coe,accepted,Finset.mem_filter,Finset.mem_univ,true_and,
      tableTest,accepts,Function.comp_apply,decide_eq_true_eq,Worst.Approx.compatible] using hs
  · intro s _ t _ he
    funext i
    rw [← lift_at k h s i,← lift_at k h t i,he]

noncomputable def tableSuccess (h : LayoutFit k l m) (F : Observation l → System k) (b : ℕ) :=
  BoundedMoment.expectation (Pair.instanceDraw (dimension l) (count l) (fresh l))
    (fun x ↦ flag (covers k h x.1 (F x.2) b))

theorem table_le (h : LayoutFit k l m) (F : Observation l → System k) (b : ℕ) :
    tableSuccess k h F b ≤ score (fresh l) (tableTest k h F b) := by
  apply Span.mono_E
  intro x
  have hx : covers k h x.1 (F x.2) b → tableTest k h F b x.1 x.2 = true := by
    intro hc
    exact decide_eq_true (trim_consistent k h _ _ _ hc)
  unfold flag
  split_ifs <;> norm_num
  tauto

theorem room : ∀ᶠ i in atTop, ∀ j ≤ i^2, 2 * (dimension j + 1) ≤ 2^remaining i := by
  filter_upwards [eventually_polynomial_lt ((2 * (size+1)).comp (Polynomial.X^2)),
    space] with i hi hs
  intro j hj
  simp only [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_add,size_eq,Polynomial.eval_one] at hi
  refine le_trans ?_ (hi.le.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hs))))
  have hm : dimension j ≤ dimension (i^2) := by simpa only [size_eq] using Remix.poly_mono size hj
  omega

/-- The bound holds uniformly over larger systems of polynomially related
index, all active layouts and tolerances, and all nonuniform circuits.
The input is an ordinary LWE batch with the *fresh* noise law. -/
theorem table_bound (hl : Hard dimension) (J P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ j, i ≤ j → j ≤ i^2 → ∀ m (h : LayoutFit j i m)
        (F : Observation i → System j), computes j F (J.eval j) →
        ∀ b ≤ P.eval j * 2^j, tableSuccess j h F b ≤ ε i := by
  obtain ⟨δ,hδ,hd⟩ := sparse hl ((J + testCost 0).comp (Polynomial.X^2))
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (Worst.Approx.compatible_bound 1 (by decide) P)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,room,eventually_ge_atTop k₀,eventually_ge_atTop 1] with i hi hr h₀ h₁
  intro j hij hj m h F hf b hb
  refine (table_le j h F b).trans (hi _ ?_ ?_)
  · intro s
    refine (table_gates j (h₁.trans hij) h F b _ hf s).budget ?_
    simpa only [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_add] using Remix.poly_mono (J + testCost 0) hj
  intro X
  refine (table_card j h F b X).trans (le_trans ?_ (hr j hj))
  simpa only [one_mul] using hk₀ j (h₀.trans hij) (trimRows j i (F X)) b hb

theorem root_bound (hl : Hard dimension) (J P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ j in atTop, ∀ m (h : LayoutFit j (Remix.atRoot j) m)
        (F : Observation (Remix.atRoot j) → System j), computes j F (J.eval j) →
        ∀ b ≤ P.eval j * 2^j, tableSuccess j h F b ≤ ε j := by
  obtain ⟨δ,hδ,hd⟩ := table_bound hl J P
  refine ⟨_,Remix.index_negligible hδ,?_⟩
  filter_upwards [Remix.grows.eventually hd,Remix.smaller] with j hj hs
  exact hj j hs (by have := Remix.square_bound j; omega)

end

/-! ## Coupling a short linear image to two choices of one marked bit -/

section
open BoundedMoment
open Mini Mini.Remix Mini.Remix.Roll Mini.Remix.Roll.Wet
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [SampleableType G]
variable {l : ℕ}
local notation "r" => sideDim l
local notation "Key" => Fin (sideDim l) → Bool
local notation "Side" => Option (Fin (sideDim l))
local notation "Part" => (Option (Fin (sideDim l)) → Bool) × (Option (Fin (sideDim l)) → G)
open LeftoverHash (binarySubsetSum)
noncomputable def bitLoss (m N : ℕ) : ℝ := 2*5*(Real.sqrt ((N:ℝ)/2^m)/2)

theorem hash_le {m : ℕ} (f : (Fin m → G) → G → ℝ) (hf : ∀ A u, |f A u| ≤ 5) :
    (𝔼 A, 𝔼 u, f A u) ≤
      (𝔼 A, 𝔼 x, f A (binarySubsetSum A x)) + bitLoss m (Fintype.card G) := by
  have hg := LeftoverHash.leftover_hash_lemma
    (binarySubsetSum (D := Fin m) (G := G)) LeftoverHash.binarySubsetSum_isTwoUniversal
  have h := (abs_le.mp ((abs_expectation_sub_le_two_mul_bound_mul_tvDist _ _
    (fun p ↦ f p.1 p.2) 5 (fun _ ↦ hf _ _)).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num)))).1
  simp only [LeftoverHash.hashed,LeftoverHash.ideal,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at h
  rw [← Finset.univ_product_univ,Finset.expect_product] at h
  simp only [Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  unfold bitLoss
  linarith only [h]

def branch (A : Fin r → G) (x y : Key) (b : Bool) : Part :=
  (cons b (if b then y else x),cons (binarySubsetSum A x - binarySubsetSum A y) A)

noncomputable def planted (f : (Part) → ℝ) :=
  𝔼 A : Fin r → G, 𝔼 x, 𝔼 y, 𝔼 b, f (branch A x y b)

theorem bit_le (f : (Part) → ℝ) (hf : ∀ p, |f p| ≤ 5) :
    (𝔼 p, f p) ≤ planted f + bitLoss r (Fintype.card G) := by
  have h₀ (x : Key) := hash_le (m := r)
    (fun A u ↦ f (cons false x, cons (binarySubsetSum A x - u) A)) (fun _ _ ↦ hf _)
  have h₁ (y : Key) := hash_le (m := r)
    (fun A u ↦ f (cons true y, cons (u - binarySubsetSum A y) A)) (fun _ _ ↦ hf _)
  have h (b : Bool) (z : Key) :
      (𝔼 B : Side → G, f (cons b z,B)) ≤
        (𝔼 A : Fin r → G, 𝔼 t, f (if b then branch A t z true else branch A z t false)) +
        bitLoss r (Fintype.card G) := by
    rw [side_mean,Finset.expect_comm]
    cases b
    · refine le_trans (le_of_eq ?_) (h₀ z)
      apply Finset.expect_congr rfl
      intro A _
      exact (Fintype.expect_equiv (Equiv.subLeft (binarySubsetSum A z)) _ _ (fun _ ↦ rfl)).symm
    · refine le_trans (le_of_eq ?_) (h₁ z)
      apply Finset.expect_congr rfl
      intro A _
      exact (Fintype.expect_equiv (Equiv.subRight (binarySubsetSum A z)) _ _ (fun _ ↦ rfl)).symm
  have ht := Finset.expect_le_expect (s := Finset.univ) fun b _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun z _ ↦ h b z
  rw [← Finset.univ_product_univ,Finset.expect_product,side_mean]
  refine ht.trans_eq ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  congr 1
  unfold planted
  conv_rhs =>
    arg 2
    ext A
    arg 2
    ext x
    rw [Finset.expect_comm]
  conv_rhs =>
    arg 2
    ext A
    rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  cases b
  · rfl
  · rw [Finset.expect_comm]
    rfl

omit [DecidableEq G] [SampleableType G] in
theorem planted_le (f : (Part) → ℝ) (p : ℝ)
    (hf : ∀ A x y, (𝔼 b, f (branch A x y b)) ≤ p) : planted f ≤ p := by
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    Finset.expect_le Finset.univ_nonempty fun x _ ↦
    Finset.expect_le Finset.univ_nonempty fun y _ ↦ hf A x y

omit [DecidableEq G] [SampleableType G] in
theorem planted_comm (f : Bool → (Part) → ℝ) :
    (𝔼 a, planted (f a)) = planted (fun Y ↦ 𝔼 a, f a Y) := by
  unfold planted
  iterate 3
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro _ _
  rw [Finset.expect_comm]

/-- Each of the two marked bits has two possible openings of its
linear image. A bound on the four choices then holds on random inputs. -/
theorem square_le (f : (Part) → (Part) → ℝ) (hf : ∀ X Y, |f X Y| ≤ 5)
    (p : ℝ) (hp : ∀ A x y B z w,
      (𝔼 a, 𝔼 b, f (branch A x y a) (branch B z w b)) ≤ p) :
    (𝔼 X, 𝔼 Y, f X Y) ≤ p + 2 * bitLoss r (Fintype.card G) := by
  have hx (X) : |𝔼 Y, f X Y| ≤ 5 := by
    exact abs_le.mpr ⟨Finset.le_expect Finset.univ_nonempty fun Y _ ↦ (abs_le.mp (hf X Y)).1,
      Finset.expect_le Finset.univ_nonempty fun Y _ ↦ (abs_le.mp (hf X Y)).2⟩
  refine (bit_le (fun X ↦ 𝔼 Y, f X Y) hx).trans ?_
  rw [two_mul,← add_assoc]
  apply add_le_add_left
  refine planted_le _ _ fun A x y ↦ ?_
  have h := Finset.expect_le_expect (s := Finset.univ) fun a _ ↦
    bit_le (f (branch A x y a)) (hf _)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,planted_comm] at h
  refine h.trans (add_le_add ?_ le_rfl)
  refine planted_le _ _ fun B z w ↦ ?_
  rw [Finset.expect_comm]
  exact hp A x y B z w

end

/-! ## Four secrets giving the same short linear image -/

section
open BoundedMoment
open Mini Mini.Remix Mini.Remix.Roll Mini.Remix.Roll.Wet
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation
open LeftoverHash (binarySubsetSum)
variable {k l v d : ℕ} [NeZero v]
local notation "r" => sideDim l
local notation "V" => ZMod v
local notation "n" => dimension l
local notation "G" => Fin d → V
local notation "Cmat" => Matrix (Fin n) (Fin d) V
local notation "Key" => Fin (sideDim l) → Bool
local notation "Side" => Option (Fin (sideDim l))
local notation "Part" => (Option (Fin (sideDim l)) → Bool) × (Option (Fin (sideDim l)) → (G))
variable {i : {j : Edge k // live k l j}} (L : Layout k i)
theorem branch_sum {T : Type} [AddCommGroup T] (A : Fin r → T) (x y : Key) (b : Bool) :
    binarySubsetSum (branch A x y b).2 (branch A x y b).1 = binarySubsetSum A x := by
  unfold branch binarySubsetSum
  rw [Fintype.sum_option]
  cases b <;> simp only [cons,Bool.false_eq_true,↓reduceIte] <;> abel

def packagePair : ((Part) × (Part)) ≃ (Cmat × Bits n) where
  toFun p := (Matrix.of (Rectangle.join L (p.1.2,p.2.2)), Rectangle.join L (p.1.1,p.2.1))
  invFun z :=
    let S := (Rectangle.join L).symm z.2
    let A := (Rectangle.join L).symm (Matrix.of.symm z.1)
    ((S.1,A.1),(S.2,A.2))
  left_inv p := by simp
  right_inv z := by
    simp
    rfl

omit [NeZero v] in
theorem package_image (A B : Fin r → (G)) (x y z t : Key) (a b : Bool) :
    let p := packagePair L (branch A x y a,branch B z t b)
    binaryEmbed p.2 ᵥ* p.1 = binarySubsetSum A x + binarySubsetSum B z := by
  have h (X Y : Part) :
      let p := packagePair L (X,Y)
      binaryEmbed p.2 ᵥ* p.1 = binarySubsetSum X.2 X.1 + binarySubsetSum Y.2 Y.1 := by
    funext j
    simp only [packagePair,Equiv.coe_fn_mk,vecMul,dotProduct,Matrix.of_apply]
    rw [← L.place.sum_comp,Fintype.sum_sum_type]
    simp only [binaryEmbed,joined,Sum.elim_inl,Sum.elim_inr,binarySubsetSum,Pi.add_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_apply,ite_apply,Pi.zero_apply]
  simpa only [branch_sum] using h (branch A x y a) (branch B z t b)

/-- No efficiency condition on the choice of the transcript from the
matrix and the shared linear image is needed here. -/
theorem average_le (f : Bits n → Observation l → ℝ) (hf : ∀ s X, |f s X| ≤ 5)
    (g : Cmat → (G) → Observation l) (p : ℝ)
    (hp : ∀ (X Y : Bool → Side → Bool), (∀ a, X a none = a) → (∀ b, Y b none = b) →
      ∀ Z, (𝔼 a, 𝔼 b, f (Rectangle.join L (X a,Y b)) Z) ≤ p) :
    (𝔼 C : Cmat, 𝔼 s : Bits n, f s (g C (binaryEmbed s ᵥ* C))) ≤
        p + 2 * bitLoss r (v^d) := by
  let H := fun z : Cmat × Bits n ↦ f z.2 (g z.1 (binaryEmbed z.2 ᵥ* z.1))
  let K := fun X Y : Part ↦ H (packagePair L (X,Y))
  have he := Fintype.expect_equiv (packagePair (v := v) (d := d) L)
    (fun t ↦ K t.1 t.2) H (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at he
  conv_rhs at he => rw [← Finset.univ_product_univ,Finset.expect_product]
  change (𝔼 C : Cmat, 𝔼 s : Bits n, H (C,s)) ≤ _
  rw [← he,← show Fintype.card (G) = v^d by simp [ZMod.card]]
  refine square_le K (fun _ _ ↦ hf _ _) p ?_
  intro A x y B z t
  simp only [K,H,package_image]
  exact hp (fun a ↦ (branch A x y a).1) (fun b ↦ (branch B z t b).1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (g (packagePair L (branch A x y false,branch B z t false)).1
      (binarySubsetSum A x + binarySubsetSum B z))

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
