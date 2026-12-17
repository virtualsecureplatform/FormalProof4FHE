import FormalProof4FHE.LWE.GSWOneCircularSwitchSlice

/-! # Public reflections with synchronized labels on arbitrary coordinate groups -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate

variable {q n d m : ℕ} [NeZero q]

def copy (ρ : Fin m → Option (Fin d)) (s : Bits d) : Bits m :=
  fun i ↦ (ρ i).elim false s

def linked (ρ : Fin m → Option (Fin d)) (b : Bits m) (s : Bits d) :=
  Parity.combine b (copy ρ s)

omit [NeZero q] in
theorem affine (ρ : Fin m → Option (Fin d)) (b : Bits m) {l : ℕ} (B : Masks q m l) :
    ∃ U : BatchTranscript (ZMod q) d l, ∀ s : Bits d,
      vecMul (binaryEmbed (linked ρ b s)) B = U.2 - vecMul (binaryEmbed s) U.1 := by
  classical
  suffices ∀ S : Finset (Fin m), ∃ U : BatchTranscript (ZMod q) d l, ∀ s : Bits d,
      ∀ j, (∑ i ∈ S, (binaryEmbed (linked ρ b s) i : ZMod q) * B i j) =
        U.2 j - vecMul (binaryEmbed s) U.1 j by
    obtain ⟨U,h⟩ := this Finset.univ
    exact ⟨U,fun s ↦ funext (h s)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨U,h⟩ := ih
    let V : Masks q d l := fun a j ↦ if ρ i = some a then
      (if b i then B i j else -B i j) else 0
    refine ⟨(V + U.1,(fun j ↦ if b i then B i j else 0) + U.2),?_⟩
    intro s j
    simp only [Finset.sum_insert hi,h,vecMul_add,Pi.add_apply]
    have he : (binaryEmbed (linked ρ b s) i : ZMod q) * B i j =
        (if b i then B i j else 0) - vecMul (binaryEmbed s) V j := by
      cases hr : ρ i with
      | none => cases hb : b i <;>
          simp [V,vecMul,dotProduct,binaryEmbed,linked,copy,Parity.combine,hr,hb]
      | some a =>
        cases hb : b i <;> cases hs : s a <;>
          simp [V,vecMul,dotProduct,binaryEmbed,linked,copy,Parity.combine,hr,hb,hs,mul_ite]
    rw [he]
    abel

variable (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Out" => Masks q (n-d) M
variable (ρ : Fin (n-d) → Option (Fin d))

theorem fixed {ε : ℝ} (h : Controlled g p e χ D ε) (a T : Raw) (b : Bits (n-d)) :
    (𝔼 s, |sensitivity g p D (whole n) χ a T (join e Bool (s,linked ρ b s))|) ≤ ε + ε := by
  simp only [split_change g p e]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
  let C := (masks e).symm T.1
  obtain ⟨U,hu⟩ := affine ρ b B
  obtain ⟨W,hw⟩ := affine ρ b (B - C.2)
  let V : Half := (C.1 + W.1,T.2 + W.2)
  let z := extra g p e Parity.emptyBits B + a
  have hz (s : Bits d) : extra g p e (linked ρ b s) B + a =
      pad e (0,phase g p U s) + z := by
    unfold z extra
    rw [← add_assoc]
    apply congrArg (· + a)
    refine Prod.ext ?_ ?_
    · change _ = (masks e (0,0)) + _
      have hm : masks e (0,0) = (0 : Masks q n M) := by
        ext i j
        change Sum.elim (0 : Masks q d M) (0 : Out) (e.symm i) j = _
        cases e.symm i <;> rfl
      rw [hm,zero_add]
    · change _ = phase g p U s + vecMul (binaryEmbed Parity.emptyBits) B
      rw [hu]
      have he : (binaryEmbed Parity.emptyBits : Fin (n-d) → ZMod q) = 0 := by
        funext i; simp [binaryEmbed,Parity.emptyBits]
      rw [he,zero_vecMul,add_zero]
      rfl
  have ha (s : Bits d) :
      phase g p (restrictShift g p e (linked ρ b s) T) s + phase g p U s = phase g p V s := by
    have hf := hw s
    rw [vecMul_sub,hu] at hf
    change T.2 - vecMul (binaryEmbed (linked ρ b s)) C.2 - vecMul (binaryEmbed s) C.1 +
      (U.2 - vecMul (binaryEmbed s) U.1) = T.2 + W.2 - vecMul (binaryEmbed s) (C.1 + W.1)
    rw [vecMul_add,show W.2 = _ from sub_eq_iff_eq_add'.mp hf.symm]
    abel
  have hs (s : Bits d) :
      sensitivity g p D e χ (extra g p e (linked ρ b s) B + a)
        (restrictShift g p e (linked ρ b s) T) s =
      sensitivity g p D e χ z V s - sensitivity g p D e χ z U s := by
    rw [normalize,hz]
    unfold sensitivity
    have hadd (u v : Fin M → ZMod q) : ((0,u) : Half) + (0,v) = (0,u+v) :=
      Prod.ext (zero_add _) rfl
    rw [← add_assoc,← pad_sum,hadd,ha,affine_score,affine_score]
    abel
  simp only [hs]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ abs_sub _ _) ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (h z V) (h z U)

def labels (t : Bits d) : Bits n := join e Bool (t,copy ρ t)

theorem diagonal {ε : ℝ} (h : Controlled g p e χ D ε) (a : Raw) (T : Bits n → Raw) :
    (𝔼 t : Bits d, 𝔼 r : Bits n,
      |sensitivity g p D (whole n) χ a (T (Parity.combine r (labels e ρ t))) r|) ≤ ε + ε := by
  let F (y r : Bits n) := |sensitivity g p D (whole n) χ a (T y) r|
  have he (l : Bits n) :
      (𝔼 r, F (Parity.combine r l) r) = 𝔼 y, F y (Parity.combine y l) := by
    refine Fintype.expect_equiv (Parity.flipBy l) _ _ fun r ↦ ?_
    have ha : Parity.flipBy l r = Parity.combine r l := by
      funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
    rw [ha,show Parity.combine (Parity.combine r l) l = r by funext i; simp [Parity.combine]]
  change (𝔼 t, 𝔼 r, F (Parity.combine r (labels e ρ t)) r) ≤ _
  simp_rw [he]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  obtain ⟨⟨u,v⟩,hy⟩ := (join e Bool).surjective y
  let b := linked ρ v u
  refine le_trans (le_of_eq ?_) (fixed g p e χ D ρ h a (T y) b)
  refine Fintype.expect_equiv (Parity.flipBy u) _ _ fun t ↦ ?_
  apply congrArg (F y)
  rw [← hy,labels,join_xor]
  congr 2
  funext i
  cases hr : ρ i <;> simp [b,linked,copy,hr,Parity.flipBy,Parity.combine]

variable (A : Flags n)

theorem subcube {ε : ℝ} (h : Controlled g p e χ D ε) :
    (𝔼 t : Bits d, |gapAt g p D (whole n) χ
      (gamePhase (toggle A (labels e ρ t)) g p (whole n))|) ≤ ε + ε := by
  have he (z : Bits n) : gamePhase (toggle A z) g p (whole n) =
      fun s ↦ phase g p (plan A g p (whole n) (Parity.combine s z)) s := by
    funext s
    rw [exact_phase,show Parity.combine s (Parity.combine s z) = z by
      funext i; simp [Parity.combine]]
  simp only [he,gap_formula]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  exact diagonal g p e χ D ρ h _ (fun y ↦ plan A g p (whole n) y -
    correction g p (whole n) b)

theorem distance (R rounds : ℕ) {ε : ℝ}
    (h : Controlled g p e (UniformInterval.sample q R rounds) D ε) :
    (𝔼 t : Bits d, |gap g p (UniformInterval.sample q R rounds) D A (labels e ρ t)|) ≤
      (ε + ε) + 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  refine le_trans ?_ (add_le_add (subcube g p e _ D ρ A h) le_rfl)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [add_comm,gap]
  exact (abs_sub_le _ _ _).trans (add_le_add (transfer _ _ _ _ _ _ _) le_rfl)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (a : Flags (dimension k)) f,
        (𝔼 t, |gap (native k) (publicSamples k) (fresh k) L a (labels u f t)|) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  have he : negligible (fun k ↦ ENNReal.ofReal (2 * ((count k:ℝ) * (1/2:ℝ)^retries k))) := by
    refine negligible_of_le ?_
      (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 2, Nat.cast_ofNat, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold retries scale
    nlinarith
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hε hε) he,?_⟩
  intro k L hd u a f
  apply distance
  intro x T
  exact h k L hd u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

/-- A decomposition of the uniform full secret into equal cells. Each coordinate
in a cell is constant, a free bit, or the complement of a free bit. -/
structure Tiles (n d : ℕ) where
  layout : Bits (n-d) → (Fin d ⊕ Fin (n-d) ≃ Fin n)
  sources : Bits (n-d) → Fin (n-d) → Option (Fin d)
  offset : Bits (n-d) → Bits (n-d)
  code : Bits (n-d) × Bits d ≃ Bits n
  law : ∀ b s, code (b,s) = join (layout b) Bool (s,linked (sources b) (offset b) s)

def grouping : Tiles n d where
  layout _ := e
  sources _ := ρ
  offset b := b
  code := Equiv.trans (show Bits (n-d) × Bits d ≃ Bits d × Bits (n-d) from
    { toFun := fun x ↦ (x.2,linked ρ x.1 x.2)
      invFun := fun x ↦ (linked ρ x.2 x.1,x.1)
      left_inv := by
        rintro ⟨b,s⟩
        simp only [Prod.mk.injEq,and_true]
        funext i; simp [linked,Parity.combine]
      right_inv := by
        rintro ⟨s,b⟩
        simp only [Prod.mk.injEq,true_and]
        funext i; simp [linked,Parity.combine] }) (join e Bool)
  law _ _ := rfl

variable (J : Tiles n d)

def piece (T : Bits (n-d) → Raw) (r : Bits n) := phase g p (T (J.code.symm r).1) r

theorem piece_bound {ε : ℝ} (h : ∀ u : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p u χ D ε)
    (T : Bits (n-d) → Raw) :
    |gapAt g p D (whole n) χ (piece g p J T)| ≤ ε + ε := by
  unfold piece
  rw [gap_formula]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans ?_
  have he (f : Bits n → ℝ) : (𝔼 r, f r) = 𝔼 x, f (J.code x) :=
    (Fintype.expect_equiv J.code _ _ fun _ ↦ rfl).symm
  rw [he,← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  simp_rw [J.law]
  exact fixed g p (J.layout c) χ D (J.sources c) (h (J.layout c)) _ _ (J.offset c)

def reflected (A : Bits (n-d) → Flags n) (center : Bits (n-d) → Bits n) (r : Bits n) :=
  let b := (J.code.symm r).1
  gamePhase (toggle (A b) (Parity.combine r (center b))) g p (whole n) r

theorem reflected_eq (A : Bits (n-d) → Flags n) (center : Bits (n-d) → Bits n) :
    reflected g p J A center =
      piece g p J (fun b ↦ plan (A b) g p (whole n) (center b)) := by
  funext r
  exact (exact_phase _ _ _ _ _ _).symm

theorem within_cell (b : Bits (n-d)) (s : Bits d) :
    Parity.combine (J.code (b,s)) (J.code (b,Parity.emptyBits)) =
      labels (J.layout b) (J.sources b) s := by
  rw [J.law,J.law,join_xor,labels]
  congr 2
  · funext i; simp [Parity.combine,Parity.emptyBits]
  · funext i
    cases h : J.sources b i <;> simp [Parity.combine,Parity.emptyBits,linked,copy,h]
    cases J.offset b i <;> simp

omit [NeZero q] in
theorem intact (b : Bits (n-d)) (s : Bits d) (u : Triangle.Index n)
    (h : ∀ t, labels (J.layout b) (J.sources b) t (Half.pair u).1 =
      labels (J.layout b) (J.sources b) t (Half.pair u).2) :
    products (q := q) (toggle Parity.emptyBits
      (Parity.combine (J.code (b,s)) (J.code (b,Parity.emptyBits)))) (J.code (b,s)) u =
        Triangle.signal 0 (J.code (b,s)) u := by
  rw [← clean,within_cell]
  simp [products,toggle,h s,Parity.emptyBits]

noncomputable def residual (T : Bits (n-d) → Raw) :=
  |accept g p D (whole n) χ (Restriction.internal (whole n) g p) -
    accept g p D (whole n) χ (piece g p J T)|

theorem comparison {ε : ℝ} (h : ∀ u : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p u χ D ε) (T : Bits (n-d) → Raw) :
    |advantage g n p χ D - residual g p χ D J T| ≤ ε + ε := by
  rw [genuine g p D (whole n) χ,residual]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold gapAt
  rw [sub_sub_sub_cancel_left]
  exact piece_bound g p χ D J h T

theorem uniform_comparison {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (J : Tiles (dimension k) (r k)) T,
        |advantage (native k) (dimension k) (publicSamples k) (fresh k) L -
          residual (native k) (publicSamples k) (fresh k) L J T| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro k L hd J T
  apply comparison
  intro u x t
  exact h k L hd u (fun _ ↦ x) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync
