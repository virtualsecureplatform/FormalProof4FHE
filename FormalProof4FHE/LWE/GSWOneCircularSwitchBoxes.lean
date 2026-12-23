import FormalProof4FHE.LWE.GSWOneCircularSwitchFibers

/-! # Weighted local corrections for the original stored game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle.Fibers.Boxes
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Separate Separate.Cube Separate.Cube.Adaptive.Threshold
open GSWStoredSecurityView GSWQuadraticPreimageGSW

variable {n d w q : ℕ} [NeZero q] (e : Fin d × Fin w ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n



def fixed (u v : Locations d w) := Finset.univ.filter fun i ↦ u i = v i

/-- Releasing a fixed location doubles the cost. -/
theorem extend (hw : 1 < w) (G : Locations d w → ℝ) (hn : ∀ u, 0 ≤ G u)
    {b : ℝ} (h : ∀ u v, (∀ i, u i ≠ v i) → (𝔼 s, G (pick u v s)) ≤ b)
    (u v : Locations d w) :
    (𝔼 s, G (pick u v s)) ≤ 2^(fixed u v).card * b := by
  induction hm : (fixed u v).card generalizing v with
  | zero =>
    rw [pow_zero,one_mul]
    apply h
    intro i hi
    have hi' : i ∈ fixed u v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [Finset.card_eq_zero.mp hm] at hi'
    exact Finset.notMem_empty _ hi'
  | succ m ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (fixed u v).card by omega)
    have he := (Finset.mem_filter.mp hi).2
    have : NeZero w := ⟨by omega⟩
    let v' := Function.update v i (u i + 1)
    have hs : fixed u v' = (fixed u v).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [v',fixed,hw.ne']
      simp [fixed,v',hj]
    have hc : (fixed u v').card = m := by rw [hs,Finset.card_erase_of_mem hi]; omega
    let F := fun s ↦ G (pick u v' s)
    have ha (s : Bits d) : G (pick u v s) ≤ F s + F (Prediction.toggle i s) := by
      cases hi' : s i
      · have ht : pick u v s = pick u v' s := by
          funext j
          by_cases hj : j = i <;> simp [pick,v',hj,hi']
        rw [ht]
        exact le_add_of_nonneg_right (hn _)
      · have ht : pick u v s = pick u v' (Prediction.toggle i s) := by
          funext j
          by_cases hj : j = i <;> simp [pick,v',hj,hi',Prediction.toggle,he]
        rw [ht]
        exact le_add_of_nonneg_left (hn _)
    refine (Finset.expect_le_expect fun s _ ↦ ha s).trans ?_
    have ht : (𝔼 s, F (Prediction.toggle i s)) = 𝔼 s, F s :=
      Fintype.expect_equiv (Prediction.toggle i) _ _ fun _ ↦ rfl
    rw [Finset.expect_add_distrib,ht,pow_succ]
    exact (add_le_add (ih v' hc) (ih v' hc)).trans_eq (by ring)

variable (B : Fin d → Finset (Bits w)) (U : Fin d → Bits w → Fin w)
  (patches : Bits n → Fin d → Bits w → Fin (errorCount g n p) → ZMod q)

def inside (r : Bits n) := ∀ i, (pack e).symm r i ∈ B i

def tag (i : Fin d) (x : Bits w) := (decide (x ∈ B i), anchor U i x)

def alone (i : Fin d) (x : Bits w) :=
  ∀ y ∈ B i, anchor U i x = anchor U i y → x = y

open scoped Classical in
noncomputable def singles (x : Fin d → Bits w) :=
  Finset.univ.filter fun i ↦ alone B U i (x i)

open scoped Classical in
noncomputable def price := 𝔼 x : Fin d → Bits w,
  if ∀ i, x i ∈ B i then (2:ℝ)^(singles B U x).card else 0

open scoped Classical in
noncomputable def benefit (r : Bits n) :=
  if inside e B r then |scoreAt e g p χ D U patches r| else 0

theorem cube (hw : 1 < w) {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (x y : Fin d → Bits w) (hy : ∀ i, anchor U i (y i) = anchor U i (x i)) :
    (𝔼 s, |scoreAt e g p χ D U patches (pack e (mix x y s))|) ≤
      2^(fixed (fun i ↦ U i (x i)) (fun i ↦ U i (y i))).card * (ε + ε) := by
  let t := pack e (fun i ↦ anchor U i (x i))
  let u := fun i ↦ U i (x i)
  let v := fun i ↦ U i (y i)
  have ht (s : Bits d) :
      flip e (loc e U (pack e (mix x y s))) (pack e (mix x y s)) = t := by
    rw [anchor_eq]
    apply congrArg (pack e)
    funext i
    cases h : s i <;> simp [mix,h,hy]
  have hu (s : Bits d) : loc e U (pack e (mix x y s)) = pick u v s := by
    funext i
    cases h : s i <;> simp [loc,mix,h,pick,u,v]
  have hr (s : Bits d) : flip e (pick u v s) t = pack e (mix x y s) := by
    rw [← hu s,← ht s,twice]
  let G := fun a ↦ |Cube.response g p χ D (flip e a t)
    (patch e g p t (flip e a t) (patches t))|
  have h := extend hw G (fun _ ↦ abs_nonneg _)
    (pair_bound e g p χ D hc t (patches t)) u v
  simp only [G,hr] at h
  simp only [scoreAt,ht]
  exact h

theorem estimate (hw : 1 < w) {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε) :
    (𝔼 r, benefit e g p χ D B U patches r) ≤ price B U * (ε + ε) := by
  classical
  choose π hp hf using fun i ↦ rotate_fibers (tag B U i)
  rw [sampling e π (benefit e g p χ D B U patches),price,Finset.expect_mul]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  let y := fun i ↦ π i (x i)
  have hy (i : Fin d) : y i ∈ B i ↔ x i ∈ B i := by
    simpa [tag,y] using congrArg Prod.fst (hp i (x i))
  have ha (i : Fin d) : anchor U i (y i) = anchor U i (x i) :=
    congrArg Prod.snd (hp i (x i))
  have hi (s : Bits d) : inside e B (pack e (mix x y s)) ↔ ∀ i, x i ∈ B i := by
    rw [inside,(pack e).symm_apply_apply]
    apply forall_congr'
    intro i
    cases hs : s i <;> simp [mix,hs,hy]
  change (𝔼 s, benefit e g p χ D B U patches (pack e (mix x y s))) ≤ _
  by_cases hx : ∀ i, x i ∈ B i
  · have hf' : fixed (fun i ↦ U i (x i)) (fun i ↦ U i (y i)) = singles B U x := by
      ext i
      simp only [fixed,singles,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h z hz he
        have heq : x i = y i := by
          by_contra hn
          exact different U i _ _ hn (ha i) h
        apply hf i (x i) heq.symm z
        simp [tag,hx i,hz,he]
      intro h
      rw [h _ ((hy i).mpr (hx i)) (ha i).symm]
    rw [ite_eq_left hx,← hf']
    have hh (s : Bits d) := (hi s).mpr hx
    simp only [benefit,hh,ite_true]
    exact cube e g p χ D U patches hw hc x y ha
  have hh (s : Bits d) : ¬ inside e B (pack e (mix x y s)) := mt (hi s).mp hx
  rw [ite_eq_right hx,zero_mul]
  simp only [benefit,hh,ite_false,Fintype.expect_const,le_refl]

open scoped Classical in
noncomputable def isolated (i : Fin d) := (B i).filter (alone B U i)

theorem price_eq :
    price B U = ∏ i, (((B i).card : ℝ) + (isolated B U i).card) / 2^w := by
  classical
  let W := fun (i : Fin d) (v : Bits w) ↦
    if v ∈ B i then (if alone B U i v then (2:ℝ) else 1) else 0
  have hz (x : Fin d → Bits w) :
      (if ∀ i, x i ∈ B i then (2:ℝ)^(singles B U x).card else 0) =
        ∏ i, W i (x i) := by
    by_cases hx : ∀ i, x i ∈ B i
    · rw [ite_eq_left hx]
      simp only [W,ite_eq_left (hx _)]
      rw [← Finset.prod_filter]
      simp [singles]
    rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W,hi])).symm
  have hs (i : Fin d) :
      ∑ v, W i v = ((B i).card : ℝ) + (isolated B U i).card := by
    have he (v : Bits w) : W i v = (if v ∈ B i then 1 else 0) +
        (if v ∈ isolated B U i then 1 else 0) := by
      by_cases h : v ∈ B i <;> by_cases j : alone B U i v <;>
        norm_num [W,h,isolated,j]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp
  rw [price,Fintype.expect_eq_sum_div_card]
  simp_rw [hz]
  rw [← Fintype.prod_sum W,Finset.prod_div_distrib]
  simp_rw [hs]
  simp [Bits]

open scoped Classical in
theorem no_singles (hs : ∀ i, ∀ x ∈ B i, ¬ alone B U i x) :
    price B U = 𝔼 r, if inside e B r then (1:ℝ) else 0 := by
  classical
  rw [price,← Fintype.expect_equiv (pack e)
    (fun x ↦ if inside e B (pack e x) then (1:ℝ) else 0)
    (fun r ↦ if inside e B r then (1:ℝ) else 0) (fun _ ↦ rfl)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [inside,(pack e).symm_apply_apply]
  by_cases h : ∀ i, x i ∈ B i
  case neg => simp [h]
  have hx : singles B U x = ∅ := by
    ext i
    simp [singles,show ¬ alone B U i (x i) from hs i _ (h i)]
  simp [hx]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

structure Box (k : ℕ) extends Policy k where
  sides : Fin (cubic k) → Finset (Bits (length k))

variable {k : ℕ}

noncomputable def cost (A : Box k) := price A.sides A.choose

noncomputable def gain (D : ViewObserver k) (A : Box k) :=
  benefit A.grid (native k) (publicSamples k) (fresh k) D A.sides A.choose A.add

theorem cost_nonneg (A : Box k) : 0 ≤ cost A := by
  rw [cost,price_eq]
  exact Finset.prod_nonneg fun i _ ↦ by positivity

theorem gain_nonneg (D : ViewObserver k) (A : Box k) (r : Bits (dimension k)) :
    0 ≤ gain D A r := by
  unfold gain benefit
  split
  · exact abs_nonneg _
  exact le_rfl

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ negligible (fun k ↦ ENNReal.ofReal (δ k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ A : Box k,
        (𝔼 r, gain D A r) ≤ cost A * δ k := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun k ↦ max (ε k + ε k) 0,fun _ ↦ le_max_right _ _,?_,?_⟩
  · simpa [ENNReal.ofReal_max] using negligible_ofReal_add hε hε
  intro k D hd A
  have hw : 1 < length k := by
    unfold length
    have : 0 < (k+1)^2 := by positivity
    omega
  refine le_trans (estimate A.grid _ _ _ _ A.sides A.choose A.add hw ?_)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (cost_nonneg A))
  intro u x b
  exact hu k _ hd u (fun _ ↦ x) (fun _ ↦ b) (fun _ ↦ ⟨0,by simp⟩)

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  {ι : ℕ → Type} [∀ k, Fintype (ι k)] (A : ∀ k, ι k → Box k) (W : ∀ k, ι k → ℝ)
  (Q : Polynomial ℕ)

noncomputable def total (k : ℕ) (r : Bits (dimension k)) :=
  ∑ i, W k i * gain (D k) (A k i) r

theorem pooled (hl : Hard cubic) (hd : Small D P) (hw : ∀ k i, 0 ≤ W k i)
    (hq : ∀ k, ∑ i, W k i * cost (A k i) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 r, total D A W k r)) := by
  obtain ⟨δ,h0,hδ,h⟩ := uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hδ Q)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold total
  rw [Finset.expect_sum_comm]
  refine le_trans (b := (∑ i, W k i * cost (A k i)) * δ k) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_expect,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h k _ (hd k) _) (hw k i)
  exact mul_le_mul_of_nonneg_right (hq k) (h0 k)

open scoped Classical in
noncomputable def fee (A : Box k) (r : Bits (dimension k)) :=
  if inside A.grid A.sides r then
    (2:ℝ)^(singles A.sides A.choose ((pack A.grid).symm r)).card else 0

theorem budget (k : ℕ) :
    ∑ i, W k i * cost (A k i) = 𝔼 r, ∑ i, W k i * fee (A k i) r := by
  classical
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_expect]
  congr 1
  refine Fintype.expect_equiv (pack (A k i).grid) _ _ fun x ↦ ?_
  simp only [fee,inside,Equiv.symm_apply_apply]

/-- Absolute contribution of the original game on any set covered
by a collection of polynomial total cost, without a bound on its size. -/
theorem genuine_on (hl : Hard cubic) (hd : Small D P) (hw : ∀ k i, 0 ≤ W k i)
    (hq : ∀ k, ∑ i, W k i * cost (A k i) ≤ ((Q.eval k : ℕ) : ℝ))
    (S : ∀ k, Finset (Bits (dimension k)))
    (hs : ∀ k, ∀ r ∈ S k, |original D k r| ≤ total D A W k r) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 r, if r ∈ S k then |original D k r| else 0)) := by
  refine negligible_of_le ?_ (pooled D A W Q hl hd hw hq)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun r _ ↦ ?_
  split
  · exact hs k r ‹_›
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw k i) (gain_nonneg _ _ _)

/-- Overlapping boxes can use different layouts. At each secret their
aggregate charge controls the loss, even for exponentially many boxes. -/
theorem security (hl : Hard cubic) (hd : Small D P) (hw : ∀ k i, 0 ≤ W k i)
    (hq : ∀ k r, ∑ i, W k i * fee (A k i) r ≤ ((Q.eval k : ℕ) : ℝ))
    (hs : ∀ k r, |original D k r| ≤ total D A W k r) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_le ?_ (pooled D A W Q hl hd hw (fun k ↦ ?_))
  · intro k
    apply ENNReal.ofReal_le_ofReal
    rw [genuine_gap]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun r _ ↦ hs k r)
  rw [budget]
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦ hq k r

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle.Fibers.Boxes
