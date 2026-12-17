import FormalProof4FHE.LWE.GSWOneCircularSwitchLocalRank
import FormalProof4FHE.LWE.GSWOneCircularSwitchActive

/-! # Selecting mask interactions by the support of the actual secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Support
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey
open Owners.Combined.Active

section Finite
variable {n m q : ℕ} [NeZero q] (j : Fin m)
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Response" => (Mat → V → ℝ)
local notation "Phase" => (Bits n → V)

def entry (i : Fin n) (r : ZMod q) : Mat :=
  fun a b ↦ if a = i ∧ b = j then r else 0

noncomputable def resample (i : Fin n) (F : Response) : Response :=
  fun A x ↦ 𝔼 r, F (A + entry j i r) x

noncomputable def delta (z w : Phase) (F : Response) (s : Bits n) :=
  𝔼 A, change z w F s A

variable (z w : Bits n → Fin m → ZMod q) (F : Masks q n m → (Fin m → ZMod q) → ℝ)
  (s : Bits n)

omit [NeZero q] in
theorem product (i : Fin n) (r : ZMod q) :
    vecMul (binaryEmbed s) (entry j i r) =
      fun l ↦ if s i = true ∧ l = j then r else 0 := by
  funext l
  by_cases h : l = j
  · cases hs : s i <;> simp [vecMul,dotProduct,entry,h,mul_ite,binaryEmbed,hs]
  simp [vecMul,dotProduct,entry,h]

theorem active (i : Fin n) (hi : s i = true) (hj : ∀ l, l ≠ j → z s l = w s l) :
    delta z w (resample j i F) s = 0 := by
  have he : vecMul (binaryEmbed s) (entry j i (z s j - w s j)) = z s - w s := by
    rw [product j s,hi]
    funext l
    by_cases h : l = j
    · simp [h]
    simp [h,hj l h]
  simp only [delta,change,value,resample,Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  let u := z s j - w s j
  refine Fintype.expect_equiv (Equiv.addRight (entry j i u)) _ _ fun A ↦ ?_
  refine Fintype.expect_equiv (Equiv.subRight u) _ _ fun r ↦ ?_
  have ha : entry (n := n) j i u + entry j i (r-u) = entry j i r := by
    ext a b
    simp [entry]
    split <;> simp
  simp only [Equiv.coe_addRight,Equiv.subRight_apply,vecMul_add,add_assoc,ha]
  unfold u
  rw [he,sub_add_cancel]

theorem inactive (i : Fin n) (hi : s i = false) :
    delta z w (resample j i F) s = delta z w F s := by
  have hz (r : ZMod q) : vecMul (binaryEmbed s) (entry j i r) = 0 := by
    rw [product j s,hi]
    simp; rfl
  unfold delta
  simp only [change,value,resample,← Finset.expect_sub_distrib]
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := ZMod q)) _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (entry j i r)) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,vecMul_add,hz,add_zero]

noncomputable def pick (i : Fin n) (b : Bool) (G : Response) : Response :=
  if b then G - resample j i G else resample j i G

noncomputable def component (v : Bits n) (G : Response) : Response :=
  Finset.univ.toList.foldr (fun i ↦ pick j i (v i)) G

theorem delta_sub (G : Response) :
    delta z w (F-G) s = delta z w F s - delta z w G s := by
  simp only [delta,change,value,Pi.sub_apply,Finset.expect_sub_distrib]
  ring

theorem pick_eq (i : Fin n) (b : Bool) (hj : ∀ l, l ≠ j → z s l = w s l) :
    delta z w (pick j i b F) s = if b = s i then delta z w F s else 0 := by
  cases hi : s i
  · cases b <;> simp [pick,delta_sub,inactive j z w F s i hi]
  · cases b <;> simp [pick,delta_sub,active j z w F s i hi hj]

theorem select_rows (v : Bits n) (hj : ∀ l, l ≠ j → z s l = w s l) (I : List (Fin n)) :
    delta z w (I.foldr (fun i ↦ pick j i (v i)) F) s =
      if ∀ i ∈ I, v i = s i then delta z w F s else 0 := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.foldr_cons,pick_eq _ _ _ _ _ _ _ hj,ih]
    by_cases h : v i = s i <;> simp [h]

theorem select_secret (v : Bits n) (hj : ∀ l, l ≠ j → z s l = w s l) :
    delta z w (component j v F) s = if v = s then delta z w F s else 0 := by
  rw [component,select_rows _ _ _ _ _ _ hj]
  simp [funext_iff]

/-- Split on a mask entry, filter each branch, and recombine in the
corresponding orthogonal subspaces. -/
noncomputable def filterRows : List (Fin n) → Finset (Bits n) → Response → Response
  | [], S, G => if S = ∅ then 0 else G
  | i :: I, S, G =>
    pick j i false (filterRows I (S.filter fun v ↦ v i = false) (pick j i false G)) +
    pick j i true (filterRows I (S.filter fun v ↦ v i = true) (pick j i true G))

noncomputable def band (S : Finset (Bits n)) := filterRows (q := q) j Finset.univ.toList S

theorem filter_eq (hj : ∀ l, l ≠ j → z s l = w s l) (I : List (Fin n))
    (S : Finset (Bits n)) :
    delta z w (filterRows j I S F) s =
      if ∃ v ∈ S, ∀ i ∈ I, v i = s i then delta z w F s else 0 := by
  have ha (G H : Response) : delta z w (G+H) s = delta z w G s + delta z w H s := by
    simp only [delta,change,value,Pi.add_apply,Finset.expect_sub_distrib,Finset.expect_add_distrib]
    ring
  induction I generalizing F S with
  | nil =>
    by_cases h : S = ∅
    · simp [filterRows,h,delta,change,value]
    have he := Finset.nonempty_iff_ne_empty.mpr h
    simp [filterRows,h,show ∃ v, v ∈ S from he]
  | cons i I ih =>
    rw [filterRows,ha,pick_eq _ _ _ _ _ _ _ hj,pick_eq _ _ _ _ _ _ _ hj,ih,ih,
      pick_eq _ _ _ _ _ _ _ hj,pick_eq _ _ _ _ _ _ _ hj]
    cases hi : s i <;> simp [hi,and_assoc]

theorem keep (S : Finset (Bits n)) (hj : ∀ l, l ≠ j → z s l = w s l) :
    delta z w (band j S F) s = if s ∈ S then delta z w F s else 0 := by
  rw [band,filter_eq _ _ _ _ _ hj]
  simp [← funext_iff]

noncomputable def mean (i : Fin n) (f : Mat → ℝ) (B : Mat) :=
  𝔼 r, f (B + entry j i r)

theorem invariant (i : Fin n) (f : Mat → ℝ) (B : Mat) (u : ZMod q) :
    mean j i f (B + entry j i u) = mean j i f B := by
  refine Fintype.expect_equiv (Equiv.addLeft u) _ _ fun r ↦ ?_
  rw [add_assoc,Equiv.coe_addLeft]
  congr 2
  ext a b
  simp [entry]
  split <;> simp

theorem orthogonal (i : Fin n) (f g : Mat → ℝ) :
    (𝔼 B, mean j i f B * (g B - mean j i g B)) = 0 := by
  simp only [mul_sub,Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  conv_rhs =>
    arg 2; ext B
    rw [show mean j i g B = 𝔼 r, g (B + entry j i r) from rfl,Finset.mul_expect]
  rw [Finset.expect_comm (f := fun B r ↦ mean j i f B * g (B + entry j i r))]
  symm
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := ZMod q)) _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (entry j i r)) _ _ fun B ↦ ?_
  rw [Equiv.coe_addRight,invariant]

noncomputable def normSq (f : Mat → ℝ) := 𝔼 B, (f B)^2

theorem pythagoras (i : Fin n) (f g : Mat → ℝ) :
    normSq (mean j i f + (g - mean j i g)) =
      normSq (mean j i f) + normSq (g - mean j i g) := by
  simp only [normSq,Pi.add_apply,Pi.sub_apply,add_sq,Finset.expect_add_distrib,
    mul_assoc,← Finset.mul_expect,orthogonal,mul_zero,add_zero]

theorem split_norm (i : Fin n) (f : Mat → ℝ) :
    normSq (mean j i f) + normSq (f - mean j i f) = normSq f := by
  rw [← pythagoras,add_sub_cancel]

theorem contract (i : Fin n) (f g : Mat → ℝ) :
    normSq (mean j i f + (g - mean j i g)) ≤ normSq f + normSq g := by
  rw [pythagoras]
  refine add_le_add ?_ ?_
  · conv_rhs => rw [← split_norm j i f]
    exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  conv_rhs => rw [← split_norm j i g]
  exact le_add_of_nonneg_left (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

variable (A Y : Masks q n m)

noncomputable def sliceMap : Response →ₗ[ℝ] (Mat → ℝ) where
  toFun G B := Local.matrix j z w G A B Y
  map_add' G H := by
    funext B
    simp only [Local.matrix_eq,map_add,Pi.add_apply,PiLp.add_apply]
  map_smul' c G := by
    funext B
    simp only [Local.matrix_eq,Pi.smul_apply,map_smul,PiLp.smul_apply,RingHom.id_apply]

theorem slice_resample (i : Fin n) :
    sliceMap j z w A Y (resample j i F) = mean j i (sliceMap j z w A Y F) := by
  funext B
  have he (r : ZMod q) : Local.splice j A (B + entry j i r) =
      Local.splice j A B + entry j i r := by
    ext a b
    by_cases h : b = j <;> simp [Local.splice,entry,h,Matrix.add_apply]
  change Local.matrix j z w (resample j i F) A B Y =
    𝔼 r, Local.matrix j z w F A (B + entry j i r) Y
  simp only [Local.matrix_eq,he,Local.rowMap,LinearMap.coe_mk,AddHom.coe_mk,
    PiLp.toLp_apply,avg,change,value,resample,← Finset.expect_sub_distrib]
  rw [Finset.expect_comm]

theorem filter_norm (I : List (Fin n)) (S : Finset (Bits n)) :
    normSq (sliceMap j z w A Y (filterRows j I S F)) ≤ normSq (sliceMap j z w A Y F) := by
  induction I generalizing F S with
  | nil =>
    rw [filterRows]
    split
    · rw [map_zero]
      simp only [normSq,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,Finset.expect_const Finset.univ_nonempty]
      exact Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    exact le_rfl
  | cons i I ih =>
    rw [filterRows,map_add]
    simp only [pick,Bool.false_eq_true,↓reduceIte,map_sub,slice_resample]
    refine (contract j i _ _).trans ((add_le_add (ih _ _) (ih _ _)).trans ?_)
    rw [map_sub,slice_resample,split_norm]

theorem moment (S : Finset (Bits n)) (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 A, 𝔼 B, 𝔼 Y, (Local.matrix j z w (band j S F) A B Y)^2) ≤ 1 / (2:ℝ)^n := by
  refine le_trans ?_ (Local.moment j z w F hj hb)
  refine Finset.expect_le_expect fun B _ ↦ ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_le_expect fun X _ ↦ filter_norm j z w F B X _ S

noncomputable def missed (S : Finset (Bits n)) :=
  𝔼 s : Bits n, if s ∈ S then (0:ℝ) else 1

theorem signed : scoreAt z F - scoreAt w F = 𝔼 s, delta z w F s := by
  rw [scoreAt,scoreAt,Finset.expect_comm,Finset.expect_comm
    (f := fun A s ↦ value w F s A)]
  simp only [delta,change,Finset.expect_sub_distrib]

theorem discard (S : Finset (Bits n)) (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) :
    |scoreAt z F - scoreAt w F - (scoreAt z (band j S F) - scoreAt w (band j S F))| ≤
      missed S := by
  rw [signed,signed,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  rw [keep j z w F t S (hj t)]
  split
  · simp
  rw [sub_zero]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  have h₁ : value z F t B ∈ Set.Icc (0:ℝ) 1 := hb _ _
  have h₂ : value w F t B ∈ Set.Icc (0:ℝ) 1 := hb _ _
  exact abs_sub_le_iff.mpr ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩

theorem one (S : Finset (Bits n)) (hj : ∀ s l, l ≠ j → z s l = w s l)
    (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1) {L : ℕ} {δ : ℝ}
    (ht : Local.Tail j (band j S F) L δ) :
    |scoreAt z F - scoreAt w F| ≤ Real.sqrt ((L:ℝ) / 2^n) + (missed S + δ) := by
  obtain ⟨U,hu,hr⟩ := ht z w hj
  have hd := discard j z w F S hj hb
  have he := Local.remove_of_moment j z w _ (moment j z w F S hj hb) U hu
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp he).1,
    (abs_le.mp he).2,(abs_le.mp hr).1,(abs_le.mp hr).2]

end Finite

def flip (n : ℕ) : Equiv.Perm (Bits n) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv _ := by funext i; simp
  right_inv _ := by funext i; simp

def window (k : ℕ) : Finset (Bits (dimension k)) :=
  Finset.univ.filter fun v ↦ (ones v).card ≤ ceiling (k+1) ∧
    (ones (flip _ v)).card ≤ ceiling (k+1)

theorem small_window_loss (k : ℕ) (hk : 1 ≤ k) : missed (window k) ≤ (1/2:ℝ)^k := by
  let a := fun s : Bits (dimension k) ↦ if ceiling (k+1) < (ones s).card then (1:ℝ) else 0
  have hu : (𝔼 s, a s) ≤ (1/2:ℝ)^(k+1) := concentration _ (by omega) (Owners.Combined.Active.size_eq k)
  have hf : (𝔼 s, a (flip _ s)) = 𝔼 s, a s :=
    Fintype.expect_equiv (flip _) _ _ fun _ ↦ rfl
  refine le_trans (b := 𝔼 s, (a s + a (flip _ s))) (Finset.expect_le_expect fun s _ ↦ ?_) ?_
  · simp only [window,Finset.mem_filter,Finset.mem_univ,true_and,a]
    split_ifs <;> first | norm_num; done | omega
  rw [Finset.expect_add_distrib,hf]
  rw [pow_succ] at hu
  linarith

noncomputable def filtered (k : ℕ) (D : ViewObserver k) (l : Fin (count k)) :=
  band l (window k) (Mask.smooth (native k) (publicSamples k) (fresh k) D)

theorem security {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (hn : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        Local.Tail l (filtered k (D k) l) (Fintype.card (Label k)) (δ k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hw : negligible (fun k ↦ ENNReal.ofReal (missed (window k))) := by
    refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact ENNReal.ofReal_le_ofReal (small_window_loss k hk)
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * (missed (window k) + δ k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hw hn) rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss hm) hb)
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  apply ENNReal.ofReal_le_ofReal
  rw [loss,← mul_add]
  have ht : 0 ≤ missed (window k) :=
    Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num
  have := hδ k
  refine Local.bounded_block _ _ _ _ u (by positivity) ?_ ?_
  · intro x T
    exact hu k _ (hd k) u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)
  intro l hl z w hj
  refine one l z w _ (window k) hj ?_ (h l hl)
  intro A x
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  change _ ≤ (1:ℝ≥0∞).toReal
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem low_rank {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        Local.Rank l (filtered k (D k) l) (Fintype.card (Label k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  refine security hl D hd (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (by simp only [ENNReal.ofReal_zero]; exact negligible_zero) ?_
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  exact ⟨u,fun l hl ↦ Local.exact_tail _ _ (h l hl)⟩

open Local

section Residual
variable {q n m : ℕ} [NeZero q]
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "E" => EuclideanSpace ℝ Mat
variable (z w : Bits n → Fin m → ZMod q) (F : Masks q n m → (Fin m → ZMod q) → ℝ)

noncomputable def sumBand (S : Finset (Bits n)) (U : Fin m → Mat → Submodule ℝ E) :=
  ∑ j : Fin m, Local.remainder j (Local.stage z w j.val) (Local.stage z w (j.val+1)) (band j S F) (U j)

theorem compare (hb : ∀ A x, F A x ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Bits n)) (U : Fin m → Mat → Submodule ℝ E) {L : ℕ}
    (hu : ∀ l, (𝔼 A, (Module.finrank ℝ (U l A):ℝ)) ≤ L) :
    |Local.total z w F U - sumBand z w F S U| ≤
      (m:ℝ) * (Real.sqrt ((L:ℝ) / 2^n) + (missed S + Real.sqrt ((L:ℝ) / 2^n))) := by
  rw [Local.total,sumBand,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ Real.sqrt ((L:ℝ) / 2^n) + (missed S + Real.sqrt ((L:ℝ) / 2^n)))
      fun l _ ↦ ?_).trans_eq (by simp [mul_add]))
  let x := Local.stage z w l.val
  let y := Local.stage z w (l.val+1)
  have hj : ∀ s i, i ≠ l → x s i = y s i := by
    intro s i hi
    have : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
    simp [x,y,Local.stage,show i.val < l.val + 1 ↔ i.val < l.val by omega]
  refine (abs_sub_le _ (scoreAt x F - scoreAt y F) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact Local.remove l x y F hj hb _ (hu l)
  refine (abs_sub_le _ (scoreAt x (band l S F) - scoreAt y (band l S F)) _).trans
    (add_le_add (discard l x y F S hj hb) ?_)
  exact remove_of_moment l x y _ (Support.moment l x y F S hj hb) _ (hu l)

end Residual

noncomputable def retained {r : ℕ → ℕ} (k : ℕ) (D : ViewObserver k) (e : LayoutAt r k)
    (U : PerColumn r k) :=
  𝔼 t, sumBand (signalAt (native k) (publicSamples k) Parity.emptyBits)
    (signalAt (native k) (publicSamples k) (cut (internalCheck e) t))
    (Mask.smooth (native k) (publicSamples k) (fresh k) D) (window k) (U t)

theorem circular_iff {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P) (e : ∀ k, LayoutAt r k)
    (U : ∀ k, PerColumn r k)
    (hu : ∀ᶠ k in Filter.atTop, ∀ t l,
      (𝔼 A, (Module.finrank ℝ (U k t l A):ℝ)) ≤ Fintype.card (Label k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |retained (r := r) k (D k) (e k) (U k)|) := by
  rw [Local.circular_iff hl D hd e U hu]
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * missed (window k))) := by
    refine negligible_of_eventuallyLE ?_
      (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible rowPolynomial)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (small_window_loss k hk) (Nat.cast_nonneg _))
  have he : negligible (fun k ↦ ENNReal.ofReal
      |Local.residual (native k) (publicSamples k) (fresh k) (D k) (e k) (U k) -
        retained (r := r) k (D k) (e k) (U k)|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add negligible_loss
      (negligible_ofReal_add hm negligible_loss))
    filter_upwards [hu] with k hk
    apply ENNReal.ofReal_le_ofReal
    rw [Local.residual,retained,← Finset.expect_sub_distrib,loss,← mul_add,← mul_add]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
    refine compare _ _ _ ?_ _ _ (hk t)
    intro A x
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  constructor
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add he hx)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((abs_sub_abs_le_abs_sub _ _).trans (abs_sub_comm _ _).le))
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add he hx)
    intro k
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [sub_zero] using abs_sub_le
        (Local.residual (native k) (publicSamples k) (fresh k) (D k) (e k) (U k))
        (retained (r := r) k (D k) (e k) (U k)) 0)

section Degree
variable {n q m : ℕ} [NeZero q] (j : Fin m)
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Response" => (Mat → V → ℝ)

def independent (i : Fin n) (F : Response) :=
  ∀ (A : Mat) x (r : ZMod q), F (A + entry j i r) x = F A x

theorem preserves (i l : Fin n) (b : Bool) {F : Response} (hi : independent j i F) :
    independent j i (pick j l b F) := by
  intro A x r
  have he : resample j l F (A + entry j i r) x = resample j l F A x := by
    unfold resample
    exact Finset.expect_congr rfl fun t _ ↦ by rw [add_right_comm,hi]
  cases b <;> simp [pick,he,hi A x r]

theorem pick_zero (i : Fin n) (b : Bool) : pick (q := q) j i b 0 = 0 := by
  have he : resample (q := q) j i 0 = 0 := by funext A x; simp [resample]
  simp [pick,he]

theorem filter_zero (I : List (Fin n)) (S : Finset (Bits n)) :
    filterRows (q := q) j I S 0 = 0 := by
  induction I generalizing S with
  | nil => simp [filterRows]
  | cons l I ih => rw [filterRows,pick_zero,pick_zero,ih,ih,pick_zero,pick_zero,zero_add]

theorem kills (I : List (Fin n)) (S : Finset (Bits n)) (F : Response)
    (h : ∀ v ∈ S, ∃ i ∈ I, v i = true ∧ independent j i F) :
    filterRows j I S F = 0 := by
  induction I generalizing S F with
  | nil =>
    have hs : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by simpa using h v hv
    simp [filterRows,hs]
  | cons l I ih =>
    have hb (b : Bool) :
        filterRows j I (S.filter fun v ↦ v l = b) (pick j l b F) = 0 := by
      by_cases hz : pick j l b F = 0
      · rw [hz,filter_zero]
      apply ih
      intro v hv
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hv
      obtain ⟨i,hi,ht,hf⟩ := h v hs
      rcases List.mem_cons.mp hi with rfl | hi
      · apply (hz _).elim
        rw [← he,ht]
        have heq : resample j i F = F := by
          funext A x
          simp only [resample,hf A x,Finset.expect_const Finset.univ_nonempty]
        simp [pick,heq]
      exact ⟨i,hi,ht,preserves j i l b hf⟩
    rw [filterRows,hb,hb,pick_zero,pick_zero,zero_add]

theorem filter_sum {ι : Type} [Fintype ι] (I : List (Fin n)) (S : Finset (Bits n))
    (F : ι → Response) :
    filterRows j I S (∑ u, F u) = ∑ u, filterRows j I S (F u) := by
  have hp (l : Fin n) (b : Bool) (G : ι → Response) :
      pick j l b (∑ u, G u) = ∑ u, pick j l b (G u) := by
    funext A x
    cases b <;> simp [pick,resample,Finset.sum_apply,Finset.expect_sum_comm,
      Finset.sum_sub_distrib]
  induction I generalizing S F with
  | nil => by_cases h : S = ∅ <;> simp [filterRows,h]
  | cons l I ih =>
    simp only [filterRows,hp,ih,Finset.sum_add_distrib]

def sparse (r : ℕ) (F : Response) : Prop :=
  ∃ (N : ℕ) (G : Fin N → Response), F = ∑ u, G u ∧
    ∀ u, ∃ T : Finset (Fin n), ceiling r < T.card ∧ ∀ i ∈ T, independent j i (G u)

end Degree

theorem vanishes (k : ℕ) (D : ViewObserver k) (l : Fin (count k))
    (h : sparse l (k+1) (Mask.smooth (native k) (publicSamples k) (fresh k) D)) :
    filtered k D l = 0 := by
  obtain ⟨N,G,he,hG⟩ := h
  rw [filtered,he,band,filter_sum]
  refine Finset.sum_eq_zero fun u _ ↦ kills _ _ _ _ ?_
  intro v hv
  obtain ⟨T,ht,hi⟩ := hG u
  have hn := (Finset.mem_filter.mp hv).2.2
  have hs : ¬ T ⊆ ones (flip _ v) := fun h ↦ ht.not_ge ((Finset.card_le_card h).trans hn)
  obtain ⟨i,hit,hiv⟩ := Finset.not_subset.mp hs
  exact ⟨i,by simp,by simpa [ones,flip] using hiv,hi i hit⟩

theorem sparse_security {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        sparse l (k+1) (Mask.smooth (native k) (publicSamples k) (fresh k) (D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply low_rank hl D hd
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  refine ⟨u,fun l hl ↦ ?_⟩
  rw [vanishes k _ _ (h l hl)]
  exact fun _ ↦ ⟨fun _ _ ↦ 0,fun _ _ ↦ 0,by simp⟩

section Adaptive
variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => Masks q n M
local notation "Body" => (Fin M → ZMod q)

def adaptive (j : Fin M) (r : ℕ) : Prop :=
  ∀ x : Body, ∃ T : Finset (Fin n), ceiling r < T.card ∧
    ∀ i ∈ T, ∀ (A : Raw) t, liftObserver g n p D (A + entry j i t,x) =
      liftObserver g n p D (A,x)

theorem smooth_sparse (j : Fin M) (r : ℕ) (h : adaptive g p D j r) :
    sparse j r (Mask.smooth g p χ D) := by
  let G := fun (x : Body) (A : Raw) (y : Body) ↦
    Pr[= x-y | ProbComp.sampleIID M χ].toReal *
      (Pr[= true | liftObserver g n p D (A,x)]).toReal
  let E := (Fintype.equivFin Body).symm
  refine ⟨_,fun u ↦ G (E u),?_,?_⟩
  · rw [E.sum_comp G]
    funext A y
    simp only [Finset.sum_apply,Mask.smooth,probOutput_bind_eq_sum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x ↦ ?_
    simp [G,ENNReal.toReal_mul]
  intro u
  obtain ⟨T,ht,hi⟩ := h (E u)
  refine ⟨T,ht,fun i hit A x t ↦ ?_⟩
  simp only [G,hi i hit]

end Adaptive

theorem adaptive_security {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hc : ∀ᶠ k in Filter.atTop, ∃ u : LayoutAt r k, ∀ l : Fin (count k),
      internalColumn (native k) (publicSamples k) u l →
        adaptive (native k) (publicSamples k) (D k) l (k+1)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply sparse_security hl D hd
  filter_upwards [hc] with k hk
  obtain ⟨u,h⟩ := hk
  exact ⟨u,fun l hl ↦ smooth_sparse _ _ _ _ _ _ (h l hl)⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Support
