import FormalProof4FHE.LWE.GSWOneCircularSwitchFamily

/-! # Full-key reflections with only a subset of the labels random -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Out" => Masks q (n-d) M

def whole (n : ℕ) : Fin n ⊕ Fin (n-n) ≃ Fin n := Prefix.splitAt le_rfl

omit [NeZero q] in
theorem pad_id {m : ℕ} (X : BatchTranscript (ZMod q) n m) : pad (whole n) X = X := by
  refine Prod.ext ?_ rfl
  ext i j
  have he : (whole n) (.inl i) = i := Fin.ext rfl
  have hi := (whole n).symm_apply_apply (.inl i)
  rw [he] at hi
  change Sum.elim X.1 (0 : Masks q (n-n) m) ((whole n).symm i) j = _
  rw [hi]
  rfl

def extra (b : Bits (n-d)) (B : Out) : Raw :=
  (masks e (0,B),vecMul (binaryEmbed b) B)

def restrictShift (b : Bits (n-d)) (T : Raw) : Half :=
  let C := (masks e).symm T.1
  (C.1, T.2 - vecMul (binaryEmbed b) C.2)

omit [NeZero q] in
theorem restrictPhase (s : Bits d) (b : Bits (n-d)) (T : Raw) :
    phase g p (restrictShift g p e b T) s = phase g p T (join e Bool (s,b)) := by
  let C := (masks e).symm T.1
  have h := joined e s b C.1 C.2
  rw [Prod.mk.eta,show masks e C = _ from (masks e).apply_symm_apply _] at h
  change T.2 - vecMul (binaryEmbed b) C.2 - vecMul (binaryEmbed s) C.1 =
    T.2 - vecMul _ T.1
  rw [h]
  abel

theorem split_score (s : Bits d) (b : Bits (n-d)) (a : Raw) :
    score (Twin.fixed χ M (join e Bool (s,b))) (onHalf g p D (whole n) a) =
      𝔼 B : Out, score (Twin.fixed χ M s) (onHalf g p D e (extra g p e b B + a)) := by
  have h : evalDist (Twin.fixed χ M (join e Bool (s,b)) >>= onHalf g p D (whole n) a) =
      evalDist (do
        let B ← $ᵗ Out
        Twin.fixed χ M s >>= onHalf g p D e (extra g p e b B + a)) := by
    simp only [Twin.fixed,bind_assoc,pure_bind,onHalf,shifted,pad_id]
    conv_lhs => rw [← split_draw (masks e), evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    rw [joined,add_right_comm _ (vecMul (binaryEmbed b) B),← add_assoc]
    have he := pad_add e (A,vecMul (binaryEmbed s) A + f) B (vecMul (binaryEmbed b) B)
    simp only at he
    rw [he]
    rfl
  unfold score
  rw [probOutput_congr rfl h,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem split_change (s : Bits d) (b : Bits (n-d)) (a T : Raw) :
    sensitivity g p D (whole n) χ a T (join e Bool (s,b)) =
      𝔼 B : Out, sensitivity g p D e χ (extra g p e b B + a) (restrictShift g p e b T) s := by
  rw [normalize]
  simp only [sensitivity, split_score g p e, Finset.expect_sub_distrib]
  refine congrArg (fun x : ℝ ↦ x - _) ?_
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  have hz (v : Fin M → ZMod q) : pad e (0,v) = (0,v) := by
    refine Prod.ext ?_ rfl
    ext i j
    change Sum.elim (0 : Masks q d M) (0 : Out) (e.symm i) j = _
    cases e.symm i <;> rfl
  rw [pad_id,add_left_comm, ← restrictPhase, ← affine_score, hz]

def Controlled (ε : ℝ) :=
  ∀ (a : Raw) (T : Half), (𝔼 s, |sensitivity g p D e χ a T s|) ≤ ε

theorem fixed_exterior {ε : ℝ} (h : Controlled g p e χ D ε)
    (a T : Raw) (b : Bits (n-d)) :
    (𝔼 s, |sensitivity g p D (whole n) χ a T (join e Bool (s,b))|) ≤ ε := by
  simp only [split_change g p e]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _ _

theorem join_xor (s t : Bits d) (b c : Bits (n-d)) :
    Parity.combine (join e Bool (s,b)) (join e Bool (t,c)) =
      join e Bool (Parity.combine s t,Parity.combine b c) := by
  funext i
  obtain ⟨v,rfl⟩ := e.surjective i
  cases v <;> simp [join,Parity.combine]

theorem diagonal {ε : ℝ} (h : Controlled g p e χ D ε)
    (a : Raw) (T : Bits n → Raw) (c : Bits (n-d)) :
    (𝔼 t : Bits d, 𝔼 r : Bits n,
      |sensitivity g p D (whole n) χ a (T (Parity.combine r (join e Bool (t,c)))) r|) ≤ ε := by
  rw [Finset.expect_comm]
  rw [← Fintype.expect_equiv (join e Bool) (fun z ↦ 𝔼 t : Bits d,
    |sensitivity g p D (whole n) χ a (T (Parity.combine (join e Bool z)
      (join e Bool (t,c)))) (join e Bool z)|) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  simp only [join_xor]
  let F (s y : Bits d) := |sensitivity g p D (whole n) χ a
    (T (join e Bool (y,Parity.combine b c))) (join e Bool (s,b))|
  have he (s : Bits d) : (𝔼 t, F s (Parity.combine s t)) = 𝔼 y, F s y :=
    Fintype.expect_equiv (Parity.flipBy s) _ _ fun _ ↦ rfl
  change (𝔼 s, 𝔼 t, F s (Parity.combine s t)) ≤ ε
  simp_rw [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ fixed_exterior g p e χ D h _ _ _

variable (A : Flags n)

theorem subcube {ε : ℝ} (h : Controlled g p e χ D ε) (c : Bits (n-d)) :
    (𝔼 t : Bits d, |gapAt g p D (whole n) χ
      (gamePhase (toggle A (join e Bool (t,c))) g p (whole n))|) ≤ ε := by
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
  exact diagonal g p e χ D h _ (fun y ↦ plan A g p (whole n) y -
    correction g p (whole n) b) c

noncomputable def gap (t : Bits n) :=
  score (real g n p χ) (D ∘ publicMap g p (whole n) (toggle A t)) - score (zero g n p χ) D

theorem origin :
    |gap g p χ D (fun _ ↦ false) (fun _ ↦ false)| = advantage g n p χ D := by
  have he : publicMap g p (whole n) (toggle (fun _ ↦ false) (fun _ ↦ false)) = id :=
    funext (Switch.identity g p (whole n))
  rw [gap,he,Function.comp_id]
  rfl

theorem distance (R rounds : ℕ) {ε : ℝ}
    (h : Controlled g p e (UniformInterval.sample q R rounds) D ε) (c : Bits (n-d)) :
    (𝔼 t : Bits d, |gap g p (UniformInterval.sample q R rounds) D A (join e Bool (t,c))|) ≤
      ε + 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  refine le_trans ?_ (add_le_add (subcube g p e _ D A h c) le_rfl)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [add_comm,gap]
  exact (abs_sub_le _ _ _).trans (add_le_add (transfer _ _ _ _ _ _ _) le_rfl)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (a : Flags (dimension k)) c,
        (𝔼 t, |gap (native k) (publicSamples k) (fresh k) L a (join u Bool (t,c))|) ≤ ε k := by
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
  refine ⟨_,negligible_ofReal_add hε he,?_⟩
  intro k L hd u a c
  apply distance
  intro x T
  exact h k L hd u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice
