import FormalProof4FHE.LWE.GSWOneCircularCommon
import FormalProof4FHE.LWE.GSWOneCircularReorderSelected
import FormalProof4FHE.LWE.GSWOneCircularAvoidCells

/-! # A common translation confined to internal quadratic columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.LocalShift
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Mask.Common
  GSWQuadraticPreimageGSW

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (W : ℕ)
local notation "M" => errorCount g n p
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "V" => (Fin M → ZMod q)
local notation "Q" => Restriction.internal e g p

def quotient (s : Bits d) : V :=
  fun j ↦ ((-(Q s j)).val / (Mask.Common.mass s * W) : ℕ)

def move (s : Bits d) : Half :=
  (fun _ j ↦ W * quotient g p e W s j, 0)

def error (s : Bits d) : V :=
  fun j ↦ ((-(Q s j)).val % (Mask.Common.mass s * W) : ℕ)

theorem decompose (s : Bits d) :
    phase g p (move g p e W s) s = Q s + error g p e W s := by
  funext j
  have h : (∑ i, (binaryEmbed s i : ZMod q)) = (Mask.Common.mass s : ZMod q) := by
    simp [Mask.Common.mass, binaryEmbed]
  simp only [phase, move, Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.add_apply, vecMul,
    dotProduct, ← Finset.sum_mul, h, quotient, error]
  have he := congrArg (Nat.cast : ℕ → ZMod q) (Nat.mod_add_div (-(Q s j)).val (Mask.Common.mass s * W))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc] at he
  conv_rhs => lhs; rw [← neg_neg (Q s j), ← he]
  abel

theorem outside (s : Bits d) (j : Fin M) (hj : Avoid.touches e g p j = false) :
    quotient g p e W s j = 0 := by
  simp [quotient, Avoid.safe e g p j hj s]

theorem bound (hw : 0 < W) (s : Bits d) (j : Fin M) :
    (LatticeCrypto.centeredRepr (error g p e W s j)).natAbs ≤ n * W := by
  apply (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
  by_cases h : Mask.Common.mass s = 0
  · have hz : (Restriction.hidden e s : Fin n → ZMod q) = 0 := by
      funext i
      obtain ⟨a,rfl⟩ := e.surjective i
      have hs (i : Fin d) : s i = false := by
        by_contra hi
        have ht : s i = true := Bool.eq_true_of_not_eq_false hi
        exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_univ i,ht⟩⟩)) h
      cases a <;> simp [Restriction.hidden, join, binaryEmbed, hs]
    have he : Q s j = 0 := by
      unfold Restriction.internal
      rw [hz]
      refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
        simp [Layout.cross]
    simp [he]
  · have hd : d ≤ n := by
      have he := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_fin] at he
      omega
    exact (Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero h) hw)).le.trans
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simpa using hd)))

theorem low (s : Bits d) (c : Fin (columns g n))
    (hc : ((fullLayout g n).weight c).val < W) :
    quotient g p e W s (Fin.natAdd p c) = 0 := by
  have bit (i : Fin n) : (Restriction.hidden e s i : ZMod q) = 0 ∨
      (Restriction.hidden e s i : ZMod q) = 1 := by
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a <;> simp [Restriction.hidden, join, binaryEmbed]
    rename_i i
    cases s i <;> simp
  have hz : -(Q s (Fin.natAdd p c)) = 0 ∨
      -(Q s (Fin.natAdd p c)) = (fullLayout g n).weight c := by
    simp only [Restriction.internal, Layout.cross, Fin.addCases_right]
    cases ht : (fullLayout g n).coordinate c with
    | none => simp [quadratic_eq_zero_of_body g c ht]
    | some i =>
      by_cases hi : i = encryptedIndex g c
      · subst i
        simp [quadratic_eq_zero_of_diagonal g c ht]
      rcases bit i with h|h <;> rcases bit (encryptedIndex g c) with h'|h' <;>
        simp [quadratic, ht, hi, dotProduct, mulVec, mul_ite, h, h']
  unfold quotient
  rcases hz with hz|hz
  · simp [hz]
  · rw [hz]
    by_cases h : Mask.Common.mass s = 0
    · simp [h]
    rw [Nat.div_eq_of_lt (hc.trans_le (Nat.le_mul_of_pos_left W (Nat.pos_of_ne_zero h)))]
    simp

variable (R rounds : ℕ) (D : Observer g n p)
local notation "χ" => UniformInterval.sample q R rounds

theorem rounded (hw : 0 < W) :
    |accept g p D e χ (fun s ↦ phase g p (move g p e W s) s) -
      accept g p D e χ Q| ≤ Reduction.loss M R rounds (n * W) := by
  unfold accept
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  unfold Restriction.game
  apply tvDist_bind_left_le_const'
  intro s
  apply tvDist_bind_left_le_const'
  intro A
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum M χ (error g p e W s)
  have hd := (tvDist_bind_right_le (fun f ↦ Restriction.reduce e g p D
    (A,vecMul (binaryEmbed s) A + Q s + f)) _ _).trans hi
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hd
  simp only [decompose, ← add_assoc (vecMul (binaryEmbed s) A) (Q s),
    add_assoc (vecMul (binaryEmbed s) A + Q s)]
  refine hd.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin M, (((n * W : ℕ) : ℝ) / (2 * R + 1) +
    2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hh := bound g p e W hw s i
  gcongr

/-- Acceptance with a translation of the hidden masks only. -/
noncomputable def translated (T : Bits d → Masks q d (errorCount g n p)) :=
  𝔼 s, 𝔼 b, 𝔼 B, score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (T s,0) + exterior g p e b B))

theorem translated_eq (T : Bits d → Masks q d (errorCount g n p)) :
    translated g p e R rounds D T =
      accept g p D e χ (fun s ↦ phase g p (T s,0) s) := by
  rw [disintegrate]
  simp only [translated, affine_score]

noncomputable def residual (T : Bits d → Masks q d (errorCount g n p)) :=
  translated g p e R rounds D (fun s ↦ (move g p e W s).1) -
    translated g p e R rounds D T

theorem estimate (hw : 0 < W) (T : Bits d → Masks q d (errorCount g n p)) :
    |advantage g n p χ D - (|residual g p e W R rounds D T|)| ≤
      Reduction.loss M R rounds (n * W) +
        |gapAt g p D e χ (fun s ↦ phase g p (T s,0) s)| := by
  rw [genuine g p D e χ, residual, translated_eq, translated_eq]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold gapAt
  have h := rounded g p e W R rounds D hw
  rw [abs_sub_comm] at h
  simp only [move] at h ⊢
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) + (d - b) by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

/-- Two translations are equivalent if substituting one for the other leaves
the observer unchanged at every possible input. -/
def Equivalent (U T : Masks q d M) : Prop :=
  ∀ X : BatchTranscript (ZMod q) n M,
    liftObserver g n p D (X + pad e (U,0)) = liftObserver g n p D (X + pad e (T,0))

theorem cancel (T : Bits d → Masks q d M)
    (h : ∀ s, Equivalent g p e D (move g p e W s).1 (T s)) :
    residual g p e W R rounds D T = 0 := by
  unfold residual translated
  apply sub_eq_zero.mpr
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  apply congrArg (score _)
  funext x
  unfold onHalf shifted
  rw [add_comm (pad e ((move g p e W s).1,0)), add_comm (pad e (T s,0)),
    ← add_assoc, ← add_assoc]
  apply h

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Table (r : ℕ → ℕ) (k : ℕ) := Masks (modulus k) (r k) (count k)

theorem uniform {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (T : Fin (N.eval k) → Table r k) (pick : Bits (r k) → Fin (N.eval k)),
        |advantage (native k) (dimension k) (publicSamples k) (fresh k) L -
          (|residual (native k) (publicSamples k) u (GSWOneCircular.weight k) (wideRadius k)
            (retries k) L (fun s ↦ T (pick s))|)| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := selected P N hl
  have ht := Mask.Transport.Flood.loss_negligible (fun k ↦ dimension k * GSWOneCircular.weight k)
    Flip.Original.size (fun k ↦ by
      rw [Flip.Original.size_eq]
      exact Nat.mul_le_mul (by omega) (by omega))
  refine ⟨_,negligible_ofReal_add ht hε,?_⟩
  intro k L hd u T pick
  refine (estimate _ _ _ _ _ _ _ (by unfold GSWOneCircular.weight; positivity) _).trans ?_
  exact add_le_add le_rfl (h k L hd u (fun i ↦ (T i,0)) pick)

theorem secure_of_cover {r : ℕ → ℕ} {P : Polynomial ℕ} (N : Polynomial ℕ) (hl : Hard r)
    (L : ∀ k, ViewObserver k) (hd : Small L P) (u : ∀ k, LayoutAt r k)
    (cover : ∀ k, ∃ T : Fin (N.eval k) → Table r k, ∀ s : Bits (r k), ∃ i,
      Equivalent (native k) (publicSamples k) (u k) (L k)
        (move (native k) (publicSamples k) (u k) (GSWOneCircular.weight k) s).1 (T i)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  obtain ⟨ε,hε,h⟩ := uniform P N hl
  refine negligible_of_le ?_ hε
  intro k
  obtain ⟨T,hT⟩ := cover k
  choose pick hx using hT
  have he := h k (L k) (hd k) (u k) T pick
  rw [cancel _ _ _ _ _ _ _ _ hx, abs_zero, sub_zero] at he
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.LocalShift
