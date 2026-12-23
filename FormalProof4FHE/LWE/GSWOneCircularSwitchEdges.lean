import FormalProof4FHE.LWE.GSWOneCircularSwitchThreshold
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Edge expansion of the response sets on full secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {q n d : ℕ} [NeZero q]

open Real in
theorem split_log (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    a * log a + b * log b + 2 * a * log 2 ≤ (a+b) * log (a+b) := by
  have hp : 0 < a+b := by positivity
  have ht : 2 * (a / (a+b)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have h := strictConcave_binEntropy.concaveOn.2
    (show (2⁻¹:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    (show 0 ≤ 2 * (a / (a+b)) by positivity) (sub_nonneg.mpr ht) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_two_inv,binEntropy_zero,
    show 2 * (a / (a+b)) * 2⁻¹ = a / (a+b) by ring] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [binEntropy,show 1 - a/(a+b) = b/(a+b) by field_simp; ring,log_inv,log_inv,
    log_div ha.ne' hp.ne',log_div hb.ne' hp.ne'] at h'
  field_simp at h'
  linarith

def inside (S : Finset (Bits d)) (x : Bits d) :=
  Finset.univ.filter fun j ↦ Prediction.toggle j x ∈ S

def countIn (S : Finset (Bits d)) := ∑ x ∈ S, (inside S x).card

def side (S : Finset (Bits d)) (i : Fin d) (b : Bool) := S.filter fun x ↦ x i = b

theorem cross (S : Finset (Bits d)) (i : Fin d) (b : Bool) :
    ∑ x ∈ side S i b, (inside S x).card ≤
      countIn (side S i b) + min (side S i b).card (side S i (!b)).card := by
  let A := side S i b
  let B := side S i (!b)
  let C := A.filter fun x ↦ Prediction.toggle i x ∈ B
  have hc : C.card ≤ min A.card B.card := by
    apply le_min (Finset.card_le_card (Finset.filter_subset _ _))
    exact Finset.card_le_card_of_injOn (Prediction.toggle i)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (Prediction.toggle i).injective.injOn
  have he (x : Bits d) (hx : x ∈ A) :
      (inside S x).card ≤ (inside A x).card + (if Prediction.toggle i x ∈ B then 1 else 0) := by
    have hb := (Finset.mem_filter.mp hx).2
    have hsub : ∀ j ∈ inside S x, j ≠ i → j ∈ inside A x := by
      intro j hj hji
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).2,by simp [Prediction.toggle,Ne.symm hji,hb]⟩⟩
    split
    · refine (Finset.card_le_card (show inside S x ⊆ insert i (inside A x) from ?_)).trans
        (Finset.card_insert_le _ _)
      intro j hj
      by_cases h : j = i
      · simp [h]
      exact Finset.mem_insert_of_mem (hsub j hj h)
    next h =>
      rw [add_zero]
      refine Finset.card_le_card fun j hj ↦ hsub j hj ?_
      rintro rfl
      exact h (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,by simp [Prediction.toggle,hb]⟩)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib]
  simpa [C,A,B,countIn] using Nat.add_le_add_left hc (countIn A)

theorem split_count (S : Finset (Bits d)) (i : Fin d) :
    countIn S ≤ countIn (side S i true) + countIn (side S i false) +
      2 * min (side S i true).card (side S i false).card := by
  have h := Nat.add_le_add (cross S i true) (cross S i false)
  simp only [Bool.not_true,Bool.not_false,min_comm (side S i false).card] at h
  have he : countIn S = (∑ x ∈ side S i true, (inside S x).card) +
      ∑ x ∈ side S i false, (inside S x).card := by
    simpa [side,countIn] using (Finset.sum_filter_add_sum_filter_not S
      (fun x ↦ x i = true) (fun x ↦ (inside S x).card)).symm
  omega

open Real in
theorem entropy (S : Finset (Bits d)) :
    (countIn S:ℝ) * log 2 ≤ (S.card:ℝ) * log S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∀ x ∈ S, ∀ y ∈ S, y = x
    · have hz : countIn S = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have ht := congrFun (he x hx _ (Finset.mem_filter.mp hi).2) i
        cases hb : x i <;> simp [Prediction.toggle,hb] at ht
      rw [hz,Nat.cast_zero,zero_mul]
      by_cases h : S.card = 0
      · simp [h]
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    push Not at he
    obtain ⟨x,hx,y,hy,hne⟩ := he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    have hb (b : Bool) : (side S j b).Nonempty := by
      by_cases hxb : x j = b
      · exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxb⟩⟩
      refine ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩⟩
      cases b <;> cases hyj : (y j) <;> cases hxj : (x j) <;> simp_all
    have hs (b : Bool) : side S j b ⊂ S := by
      refine ⟨Finset.filter_subset _ _,fun hbad ↦ ?_⟩
      exact hj (((Finset.mem_filter.mp (hbad hy)).2).trans
        (Finset.mem_filter.mp (hbad hx)).2.symm)
    let A := side S j true
    let B := side S j false
    have ha : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hb true)
    have hf : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hb false)
    have hc : (S.card:ℝ) = A.card + (B.card:ℝ) := by
      norm_cast
      simpa [A,B,side] using (S.card_filter_add_card_filter_not (fun z ↦ z j = true)).symm
    have hk : (countIn S:ℝ) ≤ countIn A + (countIn B:ℝ) +
        2 * min (A.card:ℝ) (B.card:ℝ) := by exact_mod_cast split_count S j
    have hu := mul_le_mul_of_nonneg_right hk (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    have ht := ih A (hs true)
    have hv := ih B (hs false)
    rw [hc]
    rcases le_total (A.card:ℝ) (B.card:ℝ) with h | h
    · rw [min_eq_left h] at hu
      linarith [split_log _ _ ha hf h]
    rw [min_eq_right h] at hu
    have hl := split_log _ _ hf ha h
    rw [add_comm (B.card:ℝ) (A.card:ℝ)] at hl
    linarith

def countOut (S : Finset (Bits d)) := ∑ x ∈ S, (Winner.exits S x).card

open Real in
theorem expansion (S : Finset (Bits d)) (l : ℕ) (hs : 2^l * S.card < 2^d)
    (hn : S.Nonempty) : l * S.card < countOut S := by
  have he : countIn S + countOut S = S.card * d := by
    unfold countIn countOut
    rw [← Finset.sum_add_distrib]
    have hp (x : Bits d) : (inside S x).card + (Winner.exits S x).card = d := by
      simpa [inside,Winner.exits] using (Finset.univ : Finset (Fin d)).card_filter_add_card_filter_not
        (fun i ↦ Prediction.toggle i x ∈ S)
    simp [hp]
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hh := log_lt_log (show 0 < (2:ℝ)^l * S.card by positivity)
    (show (2:ℝ)^l * S.card < 2^d by exact_mod_cast hs)
  rw [log_mul (by positivity) hp.ne',log_pow,log_pow] at hh
  have ht := mul_lt_mul_of_pos_left hh hp
  have hc : ((countIn S:ℝ) + countOut S) * log 2 = (S.card:ℝ) * d * log 2 := by
    congr 1
    exact_mod_cast he
  have hu : ((l:ℝ) * S.card) * log 2 < (countOut S:ℝ) * log 2 := by
    linarith [entropy S]
  exact_mod_cast lt_of_mul_lt_mul_right hu (log_nonneg (by norm_num))

local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

def sectionAt (S : Finset (Bits n)) (e : BlockE) (b : Bits (n-d)) :=
  Finset.univ.filter fun x ↦ join e Bool (x,b) ∈ S

theorem split_sum (S : Finset (Bits n)) (e : BlockE) (F : Bits n → ℕ) :
    ∑ x ∈ S, F x = ∑ b, ∑ x ∈ sectionAt S e b, F (join e Bool (x,b)) := by
  have h := Fintype.sum_equiv (join e Bool)
    (fun y ↦ if join e Bool y ∈ S then F (join e Bool y) else 0)
    (fun r ↦ if r ∈ S then F r else 0) (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type,Finset.sum_comm,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] at h
  simpa only [sectionAt,Finset.sum_filter] using h.symm

theorem flip_join (e : BlockE) (b : Bits (n-d)) (x : Bits d) (i : Fin d) :
    join e Bool (Prediction.toggle i x,b) =
      Prediction.toggle (e (.inl i)) (join e Bool (x,b)) := by
  funext j
  obtain ⟨u,rfl⟩ := e.surjective j
  cases u <;> simp [join,Prediction.toggle]

def loss (S : Finset (Bits n)) (j : Fin n) (r : Bits n) : ℕ :=
  if Prediction.toggle j r ∈ S then 0 else 1

theorem block (S : Finset (Bits n)) (hn : S.Nonempty) (e : BlockE) (l : ℕ)
    (hs : ∀ b, 2^l * (sectionAt S e b).card < 2^d) :
    l * S.card < ∑ r ∈ S, ∑ j : Fin d, loss S (e (.inl j)) r := by
  have hc : S.card = ∑ b, (sectionAt S e b).card := by
    simpa using split_sum S e (fun _ ↦ 1)
  have he (b : Bits (n-d)) (x : Bits d) :
      (∑ j : Fin d, loss S (e (.inl j)) (join e Bool (x,b))) =
        (Winner.exits (sectionAt S e b) x).card := by
    simp [loss,Winner.exits,sectionAt,flip_join]
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    simp
  rw [hc,Finset.mul_sum,split_sum S e]
  simp_rw [he]
  have hpos (b : Bits (n-d)) (hb : (sectionAt S e b).Nonempty) :=
    expansion _ l (hs b) hb
  refine Finset.sum_lt_sum (fun b _ ↦ ?_) ?_
  · by_cases hb : (sectionAt S e b).Nonempty
    · exact (hpos b hb).le
    simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  obtain ⟨r,hr⟩ := hn
  obtain ⟨⟨x,b⟩,rfl⟩ := (join e Bool).surjective r
  exact ⟨b,Finset.mem_univ _,hpos b ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩⟩

theorem global_bound [NeZero n] (S : Finset (Bits n)) (hn : S.Nonempty)
    (hd : d ≤ n) (l : ℕ)
    (hs : ∀ (e : BlockE) b, 2^l * (sectionAt S e b).card < 2^d) :
    n * (l * S.card) < d * countOut S := by
  let e := Prefix.splitAt hd
  let E := fun k : Fin n ↦ e.trans (Equiv.addRight k)
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun k _ ↦ block S hn (E k) l (hs _))
  have ha (r : Bits n) (j : Fin d) :
      (∑ k : Fin n, loss S (E k (.inl j)) r) = (Winner.exits S r).card := by
    rw [Fintype.sum_equiv (Equiv.addLeft (e (.inl j))) (fun k ↦ loss S (E k (.inl j)) r) (fun u ↦ loss S u r) (fun _ ↦ rfl)]
    unfold Winner.exits
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    simp [loss]
  have hb (r : Bits n) :
      (∑ k : Fin n, ∑ j : Fin d, loss S (E k (.inl j)) r) =
        d * (Winner.exits S r).card := by
    rw [Finset.sum_comm]
    simp [ha]
  rw [Finset.sum_comm (s := Finset.univ) (t := S)] at ht
  simpa [hb,countOut,Finset.mul_sum] using ht

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

noncomputable def affine (T : Raw) (s : Bits n) :=
  response g p χ D s (phase g p T s + reset g p s)

theorem restrict (T : Raw) (e : BlockE) (b : Bits (n-d)) (x : Bits d) :
    affine g p χ D T (join e Bool (x,b)) = test g p χ D e b
      (restrictShift g p e b T + correction g p e b) x := by
  unfold affine test
  congr 1
  have ha (U V : BatchTranscript (ZMod q) d (errorCount g n p)) :
      phase g p (U + V) x = phase g p U x + phase g p V x := by
    simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ha,restrictPhase,← zero_phase]
  abel

variable {l R : ℕ} {r : Bits n}

theorem full [NeZero n] (hd : d ≤ n) (hr : rest g p χ D d l R r ≠ 0)
    (T : Raw) (S : Finset (Bits n)) (hn : S.Nonempty)
    (hs : ∀ s ∈ S, |response g p χ D r 0| ≤ (R:ℝ) * |affine g p χ D T s|) :
    n * (l * S.card) < d * countOut S := by
  apply global_bound S hn hd
  intro e b
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    (retained g p χ D hr e b (restrictShift g p e b T + correction g p e b))
  intro x hx
  have h := hs _ (Finset.mem_filter.mp hx).2
  rw [restrict] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem menu [NeZero n] (hd : d ≤ n) (hr : rest g p χ D d l R r ≠ 0)
    (U : Finset Raw) {a h : ℕ} (hu : U.card ≤ 2^a) (hl : a+h ≤ l)
    (S : Finset (Bits n)) (hn : S.Nonempty)
    (hs : ∀ s ∈ S, ∃ T ∈ U, |response g p χ D r 0| ≤ (R:ℝ) * |affine g p χ D T s|) :
    n * (h * S.card) < d * countOut S := by
  classical
  apply global_bound S hn hd
  intro e b
  let L := fun T ↦ restrictShift g p e b T + correction g p e b
  let V := U.image L
  let H := hits g p χ D R (response g p χ D r 0) e b
  have hsub : sectionAt S e b ⊆ V.biUnion H := by
    intro x hx
    obtain ⟨T,ht,hx'⟩ := hs _ (Finset.mem_filter.mp hx).2
    rw [restrict] at hx'
    exact Finset.mem_biUnion.mpr ⟨L T,Finset.mem_image_of_mem L ht,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩⟩
  obtain ⟨s,hs'⟩ := hn
  obtain ⟨T,ht,_⟩ := hs s hs'
  have hv : V.Nonempty := ⟨_,Finset.mem_image_of_mem L ht⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2^a by omega)
  calc
    _ = 2^(a+h) * (sectionAt S e b).card := by rw [pow_add,mul_assoc]
    _ ≤ 2^l * (V.biUnion H).card := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl)
      (Finset.card_le_card hsub)
    _ < V.card * 2^d := combined g p χ D hr e b V hv
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_image_le.trans hu)

def exactTable (r : Bits n) : Raw := star g p r (fun s ↦ -reset g p s)

theorem exact_star (s : Bits n) (hs : s = r ∨ ∃ i, s = Prediction.toggle i r) :
    affine g p χ D (exactTable g p r) s = response g p χ D s 0 := by
  unfold affine exactTable
  rcases hs with rfl | ⟨i,rfl⟩
  · rw [center,neg_add_cancel]
  rw [adjacent,neg_add_cancel]

open scoped Classical in
noncomputable def active (R : ℕ) (r : Bits n) (U : Finset Raw) :=
  Finset.univ.filter fun s ↦ ∃ T ∈ U, |response g p χ D r 0| ≤ (R:ℝ) * |affine g p χ D T s|

theorem many [NeZero n] (hd : d ≤ n) (hr : rest g p χ D d l R r ≠ 0) (hR : 1 ≤ R)
    (U : Finset Raw) (ht : exactTable g p r ∈ U)
    {a h : ℕ} (hu : U.card ≤ 2^a) (hl : a+h ≤ l) :
    ∃ s ∈ active g p χ D R r U, ∃ I : Finset (Fin n), n * h < d * I.card ∧
      ∀ i ∈ I, ∀ T ∈ U, (R:ℝ) * |affine g p χ D T (Prediction.toggle i s)| <
        |response g p χ D r 0| := by
  let S := active g p χ D R r U
  have hn : S.Nonempty := by
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,ht,?_⟩⟩
    rw [exact_star g p χ D r (Or.inl rfl)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hR)
  have he := menu g p χ D hd hr U hu hl S hn (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  have hx : ∃ s ∈ S, n * h < d * (Winner.exits S s).card := by
    by_contra! hbad
    have hh := Finset.sum_le_sum hbad
    rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at hh
    exact he.not_ge (hh.trans (by rw [Nat.mul_comm S.card,Nat.mul_assoc]))
  obtain ⟨s,hs,hx'⟩ := hx
  refine ⟨s,hs,_,hx',fun i hi T hT ↦ lt_of_not_ge fun hge ↦ ?_⟩
  exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,hT,hge⟩)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (k : ℕ) (D : ViewObserver k)
local notation "Table" => BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)

theorem native_bound {r : Bits (dimension k)}
    (hr : rest (native k) (publicSamples k) (fresh k) D (cubic k) l R r ≠ 0)
    (U : Finset Table) {a h : ℕ} (hu : U.card ≤ 2^a) (hl : a+h ≤ l)
    (S : Finset (Bits (dimension k))) (hn : S.Nonempty)
    (hs : S ⊆ active (native k) (publicSamples k) (fresh k) D R r U) :
    2 * (k+1)^2 * h * S.card < countOut S := by
  have hp : 0 < cubic k := by unfold cubic; positivity
  let _ : NeZero (dimension k) := ⟨(hp.trans_le (Block.fits k)).ne'⟩
  have hb := menu _ _ _ _ (Block.fits k) hr U hu hl S hn
    (fun s hx ↦ (Finset.mem_filter.mp (hs hx)).2)
  have he : dimension k = cubic k * (2 * (k+1)^2) := by
    rw [← Flip.Original.size_eq]
    simp only [Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,cubic]
    ring
  conv_lhs at hb => lhs; rw [he]
  exact Nat.lt_of_mul_lt_mul_left (by simpa only [Nat.mul_assoc] using hb :
    cubic k * (2 * (k+1)^2 * h * S.card) < cubic k * countOut S)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges
