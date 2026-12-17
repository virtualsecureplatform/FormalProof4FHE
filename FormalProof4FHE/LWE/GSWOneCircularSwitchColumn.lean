import FormalProof4FHE.LWE.GSWOneCircularSwitchGates
import FormalProof4FHE.LWE.GSWOneCircularMaskFamily

/-! # Separate mask summaries for each changing column of the stored key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey

variable {n m k q : ℕ} [NeZero q] {ι : Type}
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Phase" => (Bits n → V)

def ignores (j : Fin m) (F : Mat → V → ℝ) : Prop :=
  ∀ A B : Mat, (∀ i l, l ≠ j → A i l = B i l) → F A = F B

def summary (ι : Type) (j : Fin m) (F : Mat → V → ℝ) : Prop :=
  ∃ (index : Mat → ι) (G : ι → Mat → V → ℝ),
    (∀ u, ignores j (G u)) ∧ (∀ u A x, G u A x ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ A, F A = G (index A) A

variable (z w : Bits n → Fin m → ZMod q) (F : Masks q n m → (Fin m → ZMod q) → ℝ)

noncomputable def value (z : Phase) (F : Mat → V → ℝ) (s : Bits n) (A : Mat) :=
  F A (vecMul (binaryEmbed s) A + z s)

noncomputable def change (s : Bits n) (A : Mat) :=
  value z F s A - value w F s A

noncomputable def avg (A : Mat) := 𝔼 s, change z w F s A

variable {j : Fin m} (hj : ∀ s l, l ≠ j → z s l = w s l) (hf : ignores j F)

include hj hf in
theorem row (s t : Bits n) (i : Fin n) (hs : s i = true) (ht : t i = false) :
    (𝔼 A : Mat, change z w F s A * change z w F t A) = 0 := by
  let U : Mat := fun r ↦ if r = i then z s - w s else 0
  have hu : vecMul (binaryEmbed s) U = z s - w s := by
    funext l
    simp [vecMul,dotProduct,U,ite_apply,mul_ite,binaryEmbed,hs]
  have hv : vecMul (binaryEmbed t) U = 0 := by
    funext l
    simp [vecMul,dotProduct,U,ite_apply,mul_ite,binaryEmbed,ht]
  have he (A : Mat) : F (A + U) = F A := by
    apply hf
    intro r l hl
    change A r l + U r l = A r l
    by_cases h : r = i <;> simp [U,h,hj s l hl]
  simp only [change,sub_mul,Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
  simp only [value,Equiv.coe_addRight,he,vecMul_add,hu,hv,add_zero,add_assoc,sub_add_cancel]

include hj hf in
theorem orthogonal (s t : Bits n) (hne : s ≠ t) :
    (𝔼 A : Mat, change z w F s A * change z w F t A) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (change z w F s _)]
    exact row z w F hj hf t s i ht hs
  exact row z w F hj hf s t i hs ht

include hj hf in
theorem energy (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 A : Mat, (avg z w F A)^2) ≤ 1 / (2:ℝ)^n := by
  simp only [avg,sq,Finset.expect_mul,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single s]
  · simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
    have hl : value z F s A ∈ Set.Icc (0:ℝ) 1 := hb _ _
    have hr : value w F s A ∈ Set.Icc (0:ℝ) 1 := hb _ _
    unfold change
    nlinarith [hl.1,hl.2,hr.1,hr.2]
  · exact fun t _ ht ↦ orthogonal z w F hj hf t s ht
  · simp

variable [Fintype ι]

include hj in
theorem one (h : summary ι j F) :
    |𝔼 A : Mat, avg z w F A| ≤ Real.sqrt ((Fintype.card ι : ℝ) / 2^n) := by
  obtain ⟨tag,G,hi,hb,he⟩ := h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (Tangent.mean_square _).trans ?_
  refine (Finset.expect_le_expect (g := fun A ↦ ∑ i, (avg z w (G i) A)^2) fun A _ ↦ ?_).trans ?_
  · have hx : avg z w F A = avg z w (G (tag A)) A := by simp only [avg,change,value,he]
    rw [hx]
    exact Finset.single_le_sum (f := fun i ↦ (avg z w (G i) A)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (tag A))
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ energy z w (G i) hj (hi i) (hb i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

noncomputable def scoreAt (z : Phase) (F : Mat → V → ℝ) :=
  𝔼 A, 𝔼 s, value z F s A

theorem hybrid {δ : ℝ} (S : Finset (Fin m)) (hs : ∀ s l, l ∉ S → z s l = w s l)
    (hc : ∀ j ∈ S, ∀ x y : Phase, (∀ s l, l ≠ j → x s l = y s l) →
      |scoreAt x F - scoreAt y F| ≤ δ) :
    |scoreAt z F - scoreAt w F| ≤ S.card * δ := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have he : z = w := by funext s l; exact hs s l (by simp)
    simp [he]
  | @insert j S hn ih =>
    let y : Phase := fun s l ↦ if l = j then w s l else z s l
    have hj : ∀ s l, l ≠ j → z s l = y s l := by
      intro s l h
      simp [y,h]
    have hy : ∀ s l, l ∉ S → y s l = w s l := by
      intro s l hl
      unfold y
      split
      · rfl
      next h => exact hs s l (by simp [h,hl])
    rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ),add_mul,one_mul]
    refine (abs_sub_le _ (scoreAt y F) _).trans (add_le_add ?_
      (ih y hy (fun u hu ↦ hc u (Finset.mem_insert_of_mem hu))))
    exact hc j (Finset.mem_insert_self _ _) z y hj

theorem replace (S : Finset (Fin m)) (hs : ∀ s l, l ∉ S → z s l = w s l)
    (hc : ∀ j ∈ S, summary ι j F) :
    |scoreAt z F - scoreAt w F| ≤ S.card * Real.sqrt ((Fintype.card ι : ℝ) / 2^n) := by
  apply hybrid z w F S hs
  intro l hl x y hj
  simp only [scoreAt,← Finset.expect_sub_distrib]
  exact one x y F hj (hc l hl)

theorem bound (hc : ∀ j, (∃ s, z s j ≠ w s j) → summary ι j F) :
    |scoreAt z F - scoreAt w F| ≤ (m:ℝ) * Real.sqrt ((Fintype.card ι : ℝ) / 2^n) := by
  classical
  let S := Finset.univ.filter (fun j ↦ ∃ s, z s j ≠ w s j)
  refine (replace z w F S ?_ (fun j hj ↦ hc j (Finset.mem_filter.mp hj).2)).trans ?_
  · intro s l hl
    by_contra h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,h⟩)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show S.card ≤ m by simpa using Finset.card_le_univ S)) (Real.sqrt_nonneg _)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
  (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => Masks q n M
local notation "Body" => (Fin M → ZMod q)

def factors (ι : Type) (j : Fin M) : Prop :=
  ∃ (index : Raw → ι) (K : ι → Raw → Body → ProbComp Bool),
    (∀ u A B, (∀ i l, l ≠ j → A i l = B i l) → K u A = K u B) ∧
    ∀ A x, liftObserver g n p D (A,x) = K (index A) A x

omit [NeZero q] [Fintype ι] in
theorem smooth_summary {l : Fin M} (h : factors g p D ι l) :
    summary ι l (Mask.smooth g p χ D) := by
  obtain ⟨index,K,hi,hf⟩ := h
  let G := fun u A (x : Body) ↦
    (Pr[= true | (ProbComp.sampleIID M χ >>= fun e ↦ K u A (x+e))]).toReal
  refine ⟨index,G,?_,?_,?_⟩
  · intro u A B h
    simp only [G,hi u A B h]
  · intro u A x
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  · intro A
    funext x
    simp only [Mask.smooth,G,hf]

theorem statistical (hc : ∀ l : Fin M, (∃ s, Direct.signal g p s ∅ l ≠ 0) →
    factors g p D ι l) :
    advantage g n p χ D ≤ (M:ℝ) * Real.sqrt ((Fintype.card ι : ℝ) / 2^n) := by
  let Z := fun s : Bits n ↦ Direct.signal g p s ∅
  have hb := bound Z 0 (Mask.smooth g p χ D)
    (fun l h ↦ smooth_summary g p χ D (hc l h))
  rw [← Direct.origin,Mask.signed]
  simpa only [scoreAt,value,Pi.zero_apply,add_zero,Mask.offsetMean,Mask.contrast,
    Finset.expect_sub_distrib] using hb

def signalAt (a : Flags n) (s : Bits n) : Body :=
  Direct.signal g p s ∅ - Restriction.internal (whole n) g p s + gamePhase a g p (whole n) s

theorem score_eq (a : Flags n) :
    accept g p D (whole n) χ (gamePhase a g p (whole n)) =
      scoreAt (signalAt g p a) (Mask.smooth g p χ D) := by
  have he (s : Bits n) (b : Bits (n-n)) : join (whole n) Bool (s,b) = s := by
    funext i
    have hi := (whole n).symm_apply_apply (.inl i)
    rw [show (whole n) (.inl i) = i from Fin.ext rfl] at hi
    simp [join,hi]
  rw [Switch.normalized,scoreAt]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [score,Tangent.Twin.fixed,bind_assoc,pure_bind,value,Mask.smooth,signalAt,
    Switch.observe,he,Finset.expect_const,Finset.univ_nonempty]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hx (b e u v w : Body) : b + e + u - v + w = b + (u-v+w) + e := by abel
  simp only [hx]

variable {d : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

def internalColumn (l : Fin M) : Prop :=
  ∃ u z, tag g p (whole n) l = some (u,z) ∧ (internalCheck e).edges u = true

theorem changed (t : Bits d) (l : Fin M)
    (h : ∃ s, signalAt g p Parity.emptyBits s l ≠ signalAt g p (cut (internalCheck e) t) s l) :
    internalColumn g p e l := by
  obtain ⟨s,hs⟩ := h
  cases hl : tag g p (whole n) l with
  | none => simp [signalAt,gamePhase,Switch.read,hl] at hs
  | some v =>
    obtain ⟨u,z⟩ := v
    refine ⟨u,z,hl,?_⟩
    by_contra hn
    simp [signalAt,gamePhase,Switch.read,hl,products,cut,select,hn] at hs

theorem block_bound {b : ℝ} (hb : Controlled g p e χ D b)
    (hc : ∀ l, internalColumn g p e l → factors g p D ι l) :
    advantage g n p χ D ≤ (M:ℝ) * Real.sqrt ((Fintype.card ι : ℝ) / 2^n) + b := by
  let c := internalCheck e
  have h := Partial.subcube Parity.emptyBits c.edges g p e χ D c.complete hb
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    ((M:ℝ) * Real.sqrt ((Fintype.card ι : ℝ) / 2^n)),← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun t _ ↦ ?_
  rw [genuine g p D (whole n) χ]
  have he : Restriction.internal (whole n) g p =
      gamePhase Parity.emptyBits g p (whole n) := (funext (genuine_phase g p (whole n))).symm
  rw [he]
  refine sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  rw [gapAt,gapAt,sub_sub_sub_cancel_right,score_eq,score_eq]
  exact bound _ _ _ (fun l hl ↦ smooth_summary g p χ D (hc l (changed g p e t l hl)))

abbrev Label (k : ℕ) := Bits (dimension k - k)

noncomputable def loss (k : ℕ) :=
  (count k : ℝ) * Real.sqrt ((Fintype.card (Label k) : ℝ) / 2^(dimension k))

theorem negligible_loss : negligible (fun k ↦ ENNReal.ofReal (loss k)) := by
  have hs (k : ℕ) : k ≤ dimension k := by
    refine le_trans ?_ (fits k)
    exact (Nat.le_succ k).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have h := Mask.decay (ι := Label) (Filter.Eventually.of_forall fun k ↦ by
    simp only [Label,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      ← pow_add,Nat.sub_add_cancel (hs k),le_refl])
  refine negligible_of_le ?_ (negligible_polynomial_mul h rowPolynomial)
  intro k
  rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_rfl

theorem statistical_security (L : ∀ k, ViewObserver k)
    (hc : ∀ᶠ k in Filter.atTop, ∀ l : Fin (count k),
      (∃ s, Direct.signal (native k) (publicSamples k) s ∅ l ≠ 0) →
        factors (native k) (publicSamples k) (L k) (Label k) l) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine negligible_of_eventuallyLE ?_ negligible_loss
  filter_upwards [hc] with k hk
  exact ENNReal.ofReal_le_ofReal (statistical _ _ _ _ hk)

theorem block_security {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        factors (native k) (publicSamples k) (L k) (Label k) l) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add negligible_loss hb)
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  apply ENNReal.ofReal_le_ofReal
  refine block_bound _ _ _ _ u ?_ h
  intro x T
  exact hu k _ (hd k) u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

omit [NeZero q] [Fintype ι] in
theorem of_index {l : Fin M} (idx : Raw → ι)
    (h : ∀ A B : Raw, (∀ i j, j ≠ l → A i j = B i j) → idx A = idx B →
      ∀ x, liftObserver g n p D (A,x) = liftObserver g n p D (B,x)) :
    factors g p D ι l := by
  classical
  let erase := fun A : Raw ↦ (fun i j ↦ if j = l then 0 else A i j : Raw)
  have hx (u : ι) (Z : Raw) : ∃ R : Body → ProbComp Bool, ∀ A : Raw,
      erase A = Z → idx A = u → ∀ x, liftObserver g n p D (A,x) = R x := by
    by_cases he : ∃ B, erase B = Z ∧ idx B = u
    · obtain ⟨B,hB,hi⟩ := he
      refine ⟨fun x ↦ liftObserver g n p D (B,x),?_⟩
      intro A hA hu
      refine h A B ?_ (hu.trans hi.symm)
      intro i j hj
      simpa [erase,hj] using congrArg (fun (mat : Raw) ↦ mat i j) (hA.trans hB.symm)
    · exact ⟨fun _ ↦ pure false,fun A ha hi ↦ (he ⟨A,ha,hi⟩).elim⟩
  choose R hr using hx
  refine ⟨idx,fun u A ↦ R u (erase A),?_,fun A ↦ hr _ _ A rfl rfl⟩
  intro u A B he
  apply congrArg (R u)
  funext i j
  by_cases hj : j = l
  · simp [erase,hj]
  · simp [erase,hj,he i j hj]

theorem sparse_exceptions (hl : Hard cubic) {P : Polynomial ℕ}
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ S : Gates.Pairs (dimension k), S.card ≤ (k+1)^7 ∧
      ∀ (l : Fin (count k)) u z, tag (native k) (publicSamples k) (whole (dimension k)) l =
        some (u,z) → u ∉ S → factors (native k) (publicSamples k) (L k) (Label k) l) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine block_security hl L hd ?_
  filter_upwards [hc] with k hk
  obtain ⟨S,hs,h⟩ := hk
  let _ : NeZero ((k+1)^2) := ⟨by positivity⟩
  obtain ⟨J,hj,hi⟩ := Gates.independent (d := cubic k) (m := (k+1)^2) S (by
    conv_rhs => rw [← Flip.Original.size_eq]
    simp only [Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,cubic]
    exact le_trans (Nat.add_le_add_right hs _) (le_of_eq (by ring)))
  refine ⟨Interaction.layout hj,?_⟩
  rintro l ⟨u,z,ht,he⟩
  refine h l u z ht fun hu ↦ ?_
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp
    (show block (Interaction.layout hj) (Half.pair u).1 &&
      block (Interaction.layout hj) (Half.pair u).2 = true from he)
  exact hi u hu (Layers.Paired.in_part hj _ ha) (Layers.Paired.in_part hj _ hb)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column
