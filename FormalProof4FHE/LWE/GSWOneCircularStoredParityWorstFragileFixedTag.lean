import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRateRepeat

/-! # Prediction on a fixed exterior of the genuine secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

abbrev OutsideBits := Bits (dimension k - depth k)

def externalBits (s : Secret k) : OutsideBits k := ((joinE).symm s).2

def fixedJoint (b : Out) := do
  let s ← $ᵗ Bits D
  let t := joinE (s,b)
  let X ← fixedKey t
  return (t,X)

variable (u : View k → Bool)
local notation "obs" => (fun v ↦ pure (u v) : ViewObserver k)

theorem fixed_correlation (b : Out) {ε : ℝ} (h : ∀ Z (t : HalfAt depth k), (𝔼 s, |diff k obs E Z t s|) ≤ ε)
    (a : Secret k) (w : Bits (depth k) → ℝ) (hw : ∀ s, |w s| = 1) (hz : (𝔼 s, w s) = 0) :
    |expectation (fixedJoint k E b) (fun x ↦ w (hiddenBits k E x.1) *
      (if u (save (revise k E a x.1 x.2)) then (1:ℝ) else -1))| ≤
      2 * (ε + ε) := by
  let R' := fun t : Secret k ↦ expectation (fixedKey t) (fun X ↦
    if u (save (revise k E a t X)) then (1:ℝ) else 0)
  have ha (s : Bits (depth k)) :
      R' (Restriction.join E Bool (s,b)) =
        𝔼 B, atShift k E obs (exterior g PP E b B) (tangent k E a) s :=
    response_law k E u a b s
  have hv (t : Secret k) :
      (expectation (fixedKey t) fun X ↦ if u (save (revise k E a t X)) then (1:ℝ) else -1) =
        2 * R' t - 1 := by
    unfold R'
    rw [← expectation_const_mul]
    rw [sub_eq_add_neg]
    conv_rhs => rhs; rw [← expectation_const (fixedKey t) (-1:ℝ)]
    rw [← expectation_add]
    apply congrArg (expectation _)
    funext X
    split <;> norm_num
  simp only [fixedJoint,Span.bind_E,expectation_pure,expectation_const_mul,hv]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp only [hiddenBits,Equiv.symm_apply_apply,ha,mul_sub,mul_one,
    Finset.expect_sub_distrib,hz,sub_zero,mul_left_comm (w _) (2:ℝ),← Finset.mul_expect]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun B _ ↦ balanced_bound k E obs _ (h _) _ w hw hz)


theorem fixed_uniform (hl : Hard depth) (B : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 ≤ δ j) ∧ negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (E : LayoutAt depth j) b a (τ : Tag j) (u : Reader j),
        BalancedTag τ → Reads j u (B.eval j) →
        expectation (fixedJoint j E b) (fun x ↦ if matchesTag j E a τ u x.1 x.2 then (1:ℝ) else 0) ≤ (1/2:ℝ)^j + δ j := by
  let P := Polynomial.X*(B+1)
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ max 0 (2*(ε j + ε j)),fun _ ↦ le_max_left _ _,?_,?_⟩
  · refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add hε hε))
    intro j
    simp [ENNReal.ofReal_max]
  intro j E b a τ u ht hr
  apply @predict_bound j _ _ (fixedJoint j E b) (fun x ↦ τ (hiddenBits j E x.1))
    (fun x ↦ u (storeTranscript (native j) (n := dimension j) (p := publicSamples j)
      (revise j E a x.1 x.2))) (fun x ↦ Classical.propDecidable (matchesTag j E a τ u x.1 x.2)) _ (le_max_left _ _)
  intro S hs
  obtain ⟨v,hg,hv⟩ := signed_prod j S (B.eval j) (fun i X ↦ sign
    (u (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) i))
    (fun i ↦ ⟨_,hr i,fun _ ↦ rfl⟩)
  have hd : Within P j (fun x ↦ pure (v x)) := by
    apply point_mix
    simp only [P,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact hg.budget (Nat.mul_le_mul_right _ (by simpa using S.card_le_univ))
  refine (le_abs_self _).trans (le_trans ?_ (le_max_right _ _))
  simp only [character,hv]
  exact fixed_correlation j E v b (fun Z t ↦ hu j _ hd E (fun _ ↦ Z) (fun _ ↦ t)
    (fun _ ↦ ⟨0,by simp⟩)) a (fun s ↦ character S (τ s)) (fun _ ↦ abs_character _ _) (ht S hs)


/-- The exterior secret selects an entire reader, target and correction guess. -/
structure Strategy where
  line : Fin (prime k ^ 2)
  guess : OutsideBits k → Secret k
  target : OutsideBits k → Tag k
  reader : OutsideBits k → Reader k

variable (p : Strategy k)

def Budgeted (n : ℕ) : Prop :=
  ∀ b, BalancedTag (p.target b) ∧ Reads k (p.reader b) n

def predicts (s : Secret k) (X : Batch k) : Prop :=
  let b := externalBits k (grid k p.line) s
  matchesTag k (grid k p.line) (p.guess b) (p.target b) (p.reader b) s X

theorem exterior_prediction (hl : Hard depth) (B : Polynomial ℕ) (P : ∀ j, Strategy j)
    (hp : ∀ j, Budgeted j (P j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (predicts j (P j)))) := by
  obtain ⟨δ,_,hn,hb⟩ := fixed_uniform hl B
  refine negligible_of_le ?_ (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hn)
  intro j
  apply ENNReal.ofReal_le_ofReal
  let L := grid j (P j).line
  let score := fun s : Secret j ↦ expectation (fixedRealView (p := publicSamples j)
    (native j) (fresh j) s) (fun X ↦ if predicts j (P j) s X then (1:ℝ) else 0)
  change (𝔼 s, score s) ≤ _
  rw [← Fintype.expect_equiv (Restriction.join L Bool)
    (fun q ↦ score (Restriction.join L Bool q)) score (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  have h := hb j L b ((P j).guess b) _ _ (hp j b).1 (hp j b).2
  simp only [fixedJoint,Span.bind_E,expectation_pure] at h
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at h
  have he (s : Bits (depth j)) (X : Batch j) :
      predicts j (P j) (Restriction.join L Bool (s,b)) X ↔
      matchesTag j L ((P j).guess b) ((P j).target b) ((P j).reader b)
        (Restriction.join L Bool (s,b)) X := by
    simp [predicts,externalBits,L]
  simpa only [score,he] using h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
