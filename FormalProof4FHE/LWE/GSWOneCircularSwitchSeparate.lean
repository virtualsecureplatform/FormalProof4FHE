import FormalProof4FHE.LWE.GSWOneCircularSwitchBalance

/-! # A fixed ordinary column beside a disjoint block of quadratic signals -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (e f : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Out" => Masks q (n-d) M
local notation "Body" => Fin M → ZMod q
local notation "Q" => Restriction.internal e g p

noncomputable def conditionalScore (z : Raw) (s : Bits d) (v : Body) :=
  score (Twin.fixed χ M s) (onHalf g p D e (pad e (0,v) + z))

noncomputable def joint (F : Bits d → Bits (n-d) → Body) :=
  𝔼 s, 𝔼 b, 𝔼 B, conditionalScore g p χ D e (exterior g p e b B) s (F s b)

noncomputable def complete (r : Bits n) (v : Body) :=
  score (Twin.fixed χ M r) (fun X ↦ liftObserver g n p D
    (X.1,X.2 + vecMul (binaryEmbed r) (Layout.affine g n p) +
      Layout.cross g n p (binaryEmbed r) + v))

theorem merge (s : Bits d) (b : Bits (n-d)) (v : Body) :
    (𝔼 B, conditionalScore g p χ D e (exterior g p e b B) s v) =
      complete g p χ D (join e Bool (s,b)) (v - Q s) := by
  let r := join e Bool (s,b)
  let K := fun X : Raw ↦ liftObserver g n p D
    (X.1,X.2 + vecMul (binaryEmbed r) (Layout.affine g n p) +
      Layout.cross g n p (binaryEmbed r) + (v - Q s))
  have h : evalDist (Twin.fixed χ M r >>= K) = evalDist (do
      let B ← $ᵗ Out
      Twin.fixed χ M s >>= onHalf g p D e (pad e (0,v) + exterior g p e b B)) := by
    let L := (masks (q := q) (m := M) e).trans (Equiv.subRight (Restriction.shift e g p b))
    simp only [Twin.fixed,bind_assoc,pure_bind]
    conv_lhs => rw [← split_draw L,evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun t ↦ ?_
    simp only [K,onHalf,shifted,← add_assoc,← pad_sum]
    rw [exterior_eq]
    rw [show ((A,vecMul (binaryEmbed s) A + t) : Half) + (0,v) =
        (A,vecMul (binaryEmbed s) A + v + t) from Prod.ext (add_zero _) (add_right_comm _ _ _)]
    rw [extend_eq]
    apply congrArg evalDist
    apply congrArg (liftObserver g n p D)
    refine Prod.ext rfl ?_
    dsimp only [r,L,Equiv.trans_apply,Restriction.internal]
    rw [show Equiv.subRight (Restriction.shift e g p b) (masks e (A,B)) =
      masks e (A,B) - Restriction.shift e g p b from rfl]
    abel
  change _ = score (Twin.fixed χ M r) K
  rw [score,probOutput_congr rfl h,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  rfl

theorem combine (V : Bits n → Body) :
    joint g p χ D e (fun s b ↦ Q s + V (join e Bool (s,b))) =
      𝔼 r, complete g p χ D r (V r) := by
  unfold joint
  simp_rw [merge,add_sub_cancel_left]
  let F := fun r ↦ complete g p χ D r (V r)
  rw [← Fintype.expect_equiv (join e Bool) (fun x ↦ F (join e Bool x)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product]

def apart : Prop := ∀ i j : Fin d, e (.inl i) ≠ f (.inl j)

def other (b : Bits (n-d)) : Bits d :=
  fun i ↦ join e Bool (Parity.emptyBits,b) (f (.inl i))

theorem other_eq (h : apart e f) (s : Bits d) (b : Bits (n-d)) :
    ((join f Bool).symm (join e Bool (s,b))).1 = other e f b := by
  funext i
  change join e Bool (s,b) (f (.inl i)) = _
  unfold other
  obtain ⟨j,hj⟩ := e.surjective (f (.inl i))
  cases j with
  | inl j => exact (h j i hj).elim
  | inr j => rw [← hj]; simp [join]

theorem erased (h : apart e f) :
    joint g p χ D e (fun s b ↦ Q s - Restriction.internal f g p (other e f b)) =
      accept g p D f χ 0 := by
  let V := fun r ↦ -Restriction.internal f g p ((join f Bool).symm r).1
  have h₁ := combine g p χ D e V
  have h₂ := combine g p χ D f V
  simp only [V,other_eq e f h,Equiv.symm_apply_apply,add_neg_cancel] at h₁ h₂
  simp only [sub_eq_add_neg]
  rw [h₁,← h₂]
  rw [disintegrate]
  rfl

def ordinary (j : Fin M) := ∀ s : Bits d, Q s j = 0

theorem outside (h : apart e f) (j : Fin M) (s : Bits d)
    (hj : Restriction.internal f g p s j ≠ 0) : ordinary g p e j := by
  intro x
  rw [← Orbit.phase] at hj ⊢
  revert hj
  refine Fin.addCases (m := p) (n := GSWQuadraticPreimageGSW.columns g n)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [Orbit.spread]
  open GSWQuadraticPreimageGSW in
    cases hc : (fullLayout g n).coordinate i with
    | none => simp [Orbit.spread,hc]
    | some y =>
      obtain ⟨a,ha⟩ := f.surjective (encryptedIndex g i)
      cases a with
      | inr a => simp [Orbit.spread,hc,Orbit.scalar,← ha]
      | inl a =>
        obtain ⟨b,hb⟩ := e.surjective (f (.inl a))
        cases b with
        | inl b => exact (h b a hb).elim
        | inr b =>
          have ht : e.symm (encryptedIndex g i) = .inr b := by rw [← ha,← hb]; simp
          simp [Orbit.spread,hc,Orbit.scalar,ht]

def addBody (v : Body) : Raw := pad e (0,v)

omit [NeZero q] in
theorem add_bodies (u v : Body) : addBody g p e (u+v) = addBody g p e u + addBody g p e v := by
  unfold addBody
  rw [← pad_sum,show ((0,u) : Half) + (0,v) = (0,u+v) from Prod.ext (zero_add _) rfl]

omit [NeZero q] in
theorem add_zero_body : addBody g p e 0 = 0 := by
  have h := add_bodies g p e 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show addBody g p e 0 + 0 =
    addBody g p e 0 + addBody g p e 0 by rw [add_zero]; exact h)).symm

noncomputable def probe (z : Raw) :=
  𝔼 s : Bits d, conditionalScore g p χ D e z s (Q s)

def bump (j : Fin M) (v : ZMod q) : Raw :=
  addBody g p e (fun i ↦ if i = j then v else 0)

noncomputable def randomBody (z : Raw) (j : Fin M) :=
  𝔼 v : ZMod q, probe g p χ D e (bump g p e j v + z)

/-- The auxiliary batch is the same in both branches. Only body j is resampled. -/
def draw (j : Fin M) (randomize : Bool) : ProbComp Half := do
  let s ← $ᵗ Bits d
  let X ← Twin.fixed χ M s
  let u ← $ᵗ ZMod q
  let Y := X + (0,Q s)
  return if randomize then (Y.1, Function.update Y.2 j u) else Y

theorem ordinary_body (j : Fin M) (hj : ordinary g p e j) (s : Bits d) (X : Half) :
    (X + (0,Q s) : Half).2 j = X.2 j := by
  simp [hj s]

theorem real_probe (z : Raw) (j : Fin M) :
    score (draw g p χ e j false) (onHalf g p D e z) = probe g p χ D e z := by
  unfold score draw probe conditionalScore
  simp only [bind_assoc,pure_bind,Bool.false_eq_true,↓reduceIte]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  refine evalDist_bind_congr' _ fun X ↦ ?_
  simp [onHalf,shifted,pad_sum,add_assoc]

theorem uniform_probe (z : Raw) (j : Fin M) :
    score (draw g p χ e j true) (onHalf g p D e z) = randomBody g p χ D e z j := by
  unfold randomBody probe conditionalScore score draw
  rw [Finset.expect_comm]
  simp only [bind_assoc,pure_bind,↓reduceIte]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,← BlockBinary.probOutput_bind_uniform_fintype_toReal]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  let Y : Half := X + (0,Q s)
  let E := Equiv.addLeft (Y.2 j)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  have he : (Y.1, Function.update Y.2 j (E u)) =
      Y + ((0,fun i ↦ if i = j then u else 0) : Half) := by
    refine Prod.ext (add_zero _).symm ?_
    funext i
    by_cases hi : i = j <;> simp [hi,E]
  change evalDist (onHalf g p D e z (Y.1, Function.update Y.2 j (E u))) = _
  rw [he]
  simp only [onHalf,shifted,Y,pad_sum,bump,addBody,add_assoc]

theorem cancel (z : Raw) (j : Fin M) (u : ZMod q) :
    randomBody g p χ D e (bump g p e j u + z) j = randomBody g p χ D e z j := by
  refine Fintype.expect_equiv (Equiv.addRight u) _ _ fun v ↦ ?_
  rw [← add_assoc,bump,bump,bump,← add_bodies]
  congr 2
  apply congrArg (addBody g p e)
  funext i
  by_cases h : i = j <;> simp [h]

def Safe (δ : ℝ) := ∀ (z : Raw) (j : Fin M), ordinary g p e j →
  |score (draw g p χ e j false) (onHalf g p D e z) -
    score (draw g p χ e j true) (onHalf g p D e z)| ≤ δ

theorem one {δ : ℝ} (hs : Safe g p χ D e δ) (z : Raw) (j : Fin M)
    (hj : ordinary g p e j) (u : ZMod q) :
    |probe g p χ D e z - probe g p χ D e (bump g p e j u + z)| ≤ δ + δ := by
  simp only [Safe,real_probe,uniform_probe] at hs
  refine (abs_sub_le _ (randomBody g p χ D e z j) _).trans (add_le_add (hs z j hj) ?_)
  rw [abs_sub_comm,← cancel g p χ D e z j u]
  exact hs _ _ hj

def adjustment (b : Bits (n-d)) : Body := -Restriction.internal f g p (other e f b)

def offsetAt (b : Bits (n-d)) (B : Out) (t : ℕ) : Raw :=
  addBody g p e (fun i ↦ if i.val < t then adjustment g p e f b i else 0) +
    exterior g p e b B

theorem next (b : Bits (n-d)) (B : Out) (j : Fin M) :
    offsetAt g p e f b B (j.val+1) =
      bump g p e j (adjustment g p e f b j) + offsetAt g p e f b B j.val := by
  rw [offsetAt,offsetAt,bump,← add_assoc,← add_bodies]
  apply congrArg (· + exterior g p e b B)
  apply congrArg (addBody g p e)
  funext i
  by_cases he : i = j
  · subst i; simp
  · have h : i.val ≠ j.val := fun hh ↦ he (Fin.ext hh)
    simp [he,show i.val < j.val+1 ↔ i.val < j.val by omega]

noncomputable def stage (t : ℕ) :=
  𝔼 b : Bits (n-d), 𝔼 B : Out, probe g p χ D e (offsetAt g p e f b B t)

theorem stage_eq (t : ℕ) :
    stage g p χ D e f t = joint g p χ D e (fun s b ↦ Q s +
      fun i ↦ if i.val < t then adjustment g p e f b i else 0) := by
  unfold stage joint probe
  rw [Finset.expect_comm (f := fun s b ↦ 𝔼 B, conditionalScore g p χ D e
    (exterior g p e b B) s (Q s + fun i ↦ if i.val < t then adjustment g p e f b i else 0))]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun B _ ↦ ?_
  simp only [conditionalScore,offsetAt,← add_assoc]
  rw [show ∀ x : Body, pad e (0,Q s) + addBody g p e x = pad e (0,Q s+x) from
    fun x ↦ (add_bodies g p e (Q s) x).symm]

theorem first :
    stage g p χ D e f 0 = accept g p D e χ (Restriction.internal e g p) := by
  rw [stage_eq,disintegrate]
  simp only [Nat.not_lt_zero,↓reduceIte]
  change joint g p χ D e (fun s _ ↦ Q s + 0) = _
  simp only [add_zero]
  rfl

theorem last (h : apart e f) : stage g p χ D e f M = accept g p D f χ 0 := by
  rw [stage_eq,← erased g p χ D e f h]
  simp only [Fin.isLt,↓reduceIte,adjustment,sub_eq_add_neg]

noncomputable def scoreGap (z : Raw) (j : Fin M) :=
  probe g p χ D e z - randomBody g p χ D e z j

noncomputable def contrast (j : Fin M) (b : Bits (n-d)) (B : Out) :=
  if adjustment g p e f b j = 0 then 0 else
    (scoreGap g p χ D e (offsetAt g p e f b B j.val) j -
      scoreGap g p χ D e (offsetAt g p e f b B (j.val+1)) j) / 2

theorem active (h : apart e f) (j : Fin M) (b : Bits (n-d))
    (hj : adjustment g p e f b j ≠ 0) : ordinary g p e j := by
  apply outside g p e f h j (other e f b)
  simpa [adjustment] using hj

theorem step (j : Fin M) (b : Bits (n-d)) (B : Out) :
    contrast g p χ D e f j b B =
      (probe g p χ D e (offsetAt g p e f b B j.val) -
        probe g p χ D e (offsetAt g p e f b B (j.val+1))) / 2 := by
  rw [contrast,next]
  split
  next h =>
    have hz : bump g p e j 0 = 0 := by
      simpa [bump,show (fun _ : Fin M ↦ (0:ZMod q)) = 0 from rfl] using add_zero_body g p e
    rw [h,hz,zero_add,sub_self,zero_div]
  next =>
    rw [scoreGap,scoreGap,cancel,sub_sub_sub_cancel_right]

theorem mean (j : Fin M) :
    (𝔼 b, 𝔼 B, contrast g p χ D e f j b B) =
      (stage g p χ D e f j.val - stage g p χ D e f (j.val+1)) / 2 := by
  simp only [step,stage,div_eq_mul_inv,← Finset.expect_mul,Finset.expect_sub_distrib]

noncomputable def bias := |𝔼 j, 𝔼 b, 𝔼 B, contrast g p χ D e f j b B|

theorem exact (hm : 0 < M) (h : apart e f) :
    2 * (M:ℝ) * bias g p χ D e f =
      |accept g p D e χ (Restriction.internal e g p) - accept g p D f χ 0| := by
  let A := stage g p χ D e f
  have he : (∑ j : Fin M, (A j.val - A (j.val+1))) = A 0 - A M := by
    rw [Finset.sum_fin_eq_sum_range,← Finset.sum_range_sub' A M]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [bias,← first g p χ D e f,← last g p χ D e f h]
  simp_rw [mean]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_div,he,abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : (0:ℝ) < M)]
  change _ = |A 0 - A M|
  field_simp

noncomputable def affineProbe (z : Raw) (t : Half) :=
  𝔼 s : Bits d, conditionalScore g p χ D e z s (phase g p t s)

theorem affine_gap {ε : ℝ} (h : Controlled g p e χ D ε) (z : Raw) (t : Half) (j : Fin M) :
    |affineProbe g p χ D e z t -
      𝔼 v : ZMod q, affineProbe g p χ D e (bump g p e j v + z) t| ≤ ε := by
  rw [← Finset.expect_const (s := Finset.univ) (Finset.univ_nonempty (α := ZMod q))
    (affineProbe g p χ D e z t),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  simp only [affineProbe,conditionalScore,affine_score]
  rw [abs_sub_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have he : pad e t + (bump g p e j v + z) = bump g p e j v + (pad e t + z) :=
    add_left_comm _ _ _
  simp only [he]
  exact h (pad e t + z) (0,fun i ↦ if i = j then v else 0)

theorem bound (hm : 0 < M) (h : apart e f) {ε : ℝ} (hc : Controlled g p f χ D ε) :
    |advantage g n p χ D - 2 * (M:ℝ) * bias g p χ D e f| ≤ ε := by
  rw [exact g p χ D e f hm h,genuine g p D e χ]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold gapAt
  rw [sub_sub_sub_cancel_left]
  have hz : (0 : Bits d → Body) = fun s ↦ phase g p (0 : Half) s := by
    funext s; simp [phase]
  change |gapAt g p D f χ 0| ≤ ε
  rw [hz,gap_formula]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (hc _ _)

theorem bias_le (h : apart e f) {δ : ℝ} (hδ : 0 ≤ δ) (hs : Safe g p χ D e δ) :
    bias g p χ D e f ≤ δ := by
  by_cases hm : 0 < M
  · let _ : NeZero M := ⟨hm.ne'⟩
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun j _ ↦ ?_)
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
    by_cases hj : adjustment g p e f b j = 0
    · simpa [contrast,hj] using hδ
    rw [step,next,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((one g p χ D e hs _ j (active g p e f h j b hj) _).trans (by linarith))
  · have he : M = 0 := by omega
    simp [bias,Fintype.expect_eq_sum_div_card,Fintype.card_fin,he,hδ]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def left (k : ℕ) : LayoutAt cubic k := Prefix.splitAt (Block.fits k)
def right (k : ℕ) : LayoutAt cubic k := (left k).trans Fin.revPerm

theorem separated (k : ℕ) : apart (left k) (right k) := by
  intro i j h
  have hi : (left k (.inl i)).val = i.val := rfl
  have hj : (right k (.inl j)).val = dimension k - (j.val + 1) := rfl
  have hsize := Partial.Graph.Owners.Combined.Active.size_eq k
  have hwidth := Sync.Balance.fits k
  unfold Sync.Balance.width at hwidth
  omega

noncomputable def challenge (k : ℕ) (D : ViewObserver k) :=
  bias (native k) (publicSamples k) (fresh k) D (left k) (right k)

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        2 * (count k:ℝ) * challenge k (D k)|) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine negligible_of_le ?_ hε
  intro k
  apply ENNReal.ofReal_le_ofReal
  apply bound _ _ _ _ _ _ (by change 0 < count k; unfold count errorCount publicSamples; omega)
    (separated k)
  intro x t
  exact h k _ (hd k) (right k) (fun _ ↦ x) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

theorem circular_iff {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (challenge k (D k))) := by
  have ha := approximation hl D hd
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add ha hc)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 1 ≤ count k := by unfold count errorCount publicSamples; omega
    have hv : 1 ≤ (count k:ℝ) := by exact_mod_cast hp
    have hn : 0 ≤ challenge k (D k) := abs_nonneg _
    refine le_trans (le_mul_of_one_le_left hn (by linarith : (1:ℝ) ≤ 2 * (count k:ℝ))) ?_
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_sub_comm _ _).le)
  · intro hc
    have ht : negligible (fun k ↦ ENNReal.ofReal (2 * (count k:ℝ) * challenge k (D k))) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hc (2 * rowPolynomial))
      intro k
      rw [Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
    refine negligible_of_le ?_ (negligible_ofReal_add ha ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp (le_abs_self _)

theorem security {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {δ : ℕ → ℝ}
    (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (hs : ∀ᶠ k in Filter.atTop, 0 ≤ δ k ∧
      Safe (native k) (publicSamples k) (fresh k) (D k) (left k) (δ k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff hl D hd).mpr
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [hs] with k hk
  exact ENNReal.ofReal_le_ofReal (bias_le _ _ _ _ _ _ (separated k) hk.1 hk.2)

theorem affine_uniform {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
    ∀ k z t (j : Fin (count k)),
      |affineProbe (native k) (publicSamples k) (fresh k) (D k) (left k) z t -
        𝔼 v, affineProbe (native k) (publicSamples k) (fresh k) (D k) (left k)
          (bump (native k) (publicSamples k) (left k) j v + z) t| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine ⟨ε,hε,?_⟩
  intro k z t j
  apply affine_gap
  intro x u
  exact h k _ (hd k) (left k) (fun _ ↦ x) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate
