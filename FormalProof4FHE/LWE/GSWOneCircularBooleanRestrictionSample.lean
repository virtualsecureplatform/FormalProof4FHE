import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionFormula

/-! # Free positions in uniform patterns after several restrictions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

variable {n w t L : ℕ}
local notation "SetN" => Finset (Fin n)
variable {m d a : ℕ}
local notation "Tapes" => Tape n L d
local notation "small" => (1/2:ℝ)^t
variable {u b : ℕ}
local notation "Pool" => Fin u × Fin b ↪ Fin n

abbrev Trail (L d : ℕ) := Fin d → Option (Bool × Fin L)

def emptyTrail (L d : ℕ) : Trail L d := fun _ ↦ none

def paths : Tape n L d ≃ (Fin n → Trail L d) :=
  Equiv.piComm (fun _ _ ↦ Option (Bool × Fin L))

theorem trail_card : Fintype.card (Trail L d) = (2*L+1)^d := by
  simp [Trail,Fintype.card_option]

def survives (ρ : Tapes) (i : Fin n) := paths ρ i = emptyTrail L d

theorem run_free (ρ : Tapes) (i : Fin n) (hi : survives ρ i) (x : Bits n) :
    cascade ρ x i = x i := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have ha : ρ 0 i = none := congrFun hi 0
    have hb : survives (Fin.tail ρ) i := funext fun j ↦ congrFun hi j.succ
    rw [cascade,Function.comp_apply,ih _ hb]
    simp [run,ha]

noncomputable def absent (S : SetN) (ρ : Tapes) :=
  ∏ i, if i ∈ S then (if survives ρ i then (0:ℝ) else 1) else 1

theorem absent_nonneg (S : SetN) (ρ : Tapes) : 0 ≤ absent S ρ :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem absent_mean (S : SetN) :
    (𝔼 ρ : Tapes, absent S ρ) = (1 - 1/(Fintype.card (Trail L d) : ℝ))^S.card := by
  let q := (Fintype.card (Trail L d) : ℝ)
  have hq : q ≠ 0 := by unfold q; positivity
  let F := fun i : Fin n ↦ fun a : Trail L d ↦
    if i ∈ S then (if a = emptyTrail L d then (0:ℝ) else 1) else 1
  have he (i : Fin n) :
      (∑ a, F i a) / q = if i ∈ S then 1-1/q else 1 := by
    by_cases hi : i ∈ S
    · have ht (a) : F i a = 1 - (if a = emptyTrail L d then (1:ℝ) else 0) := by
        unfold F
        split_ifs <;> norm_num
      simp only [ht,Finset.sum_sub_distrib,ite_eq_left hi,div_eq_mul_inv]
      simp [q,sub_mul]
      exact mul_inv_cancel₀ (by positivity)
    · simp [F,hi,q]
      intro he
      linarith [Nat.cast_nonneg (α := ℝ) L]
  calc
    _ = 𝔼 A : Fin n → Trail L d, ∏ i, F i (A i) := by
      apply Fintype.expect_equiv paths
      intro ρ
      simp [absent,F,survives]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : paths ρ i = emptyTrail L d <;> simp [h]
    _ = ∏ i, ((∑ a, F i a) / q) := by
      rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum F,Finset.prod_div_distrib]
      simp [q]
    _ = _ := by
      simp only [he]
      simp [q]

def block (j : Pool) (i : Fin u) := Finset.univ.image (fun a ↦ j (i,a))

theorem block_size (j : Pool) (i : Fin u) : (block j i).card = b := by
  unfold block
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun a ↦ j (i,a)) from
    fun _ _ h ↦ (Prod.mk.inj (j.injective h)).2)]
  simp

def enough (u : ℕ) (ρ : Tapes) := ∃ e : Fin u ↪ Fin n, ∀ i, survives ρ (e i)

theorem no_empty_block {j : Pool} (ρ : Tapes) (h : ∀ i, ∃ a ∈ block j i, survives ρ a) :
    enough u ρ := by
  choose a ha he using h
  refine ⟨⟨a,?_⟩,he⟩
  intro i l e
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (ha i)
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp (ha l)
  exact (Prod.mk.inj (j.injective (hv.trans (e.trans hz.symm)))).1

noncomputable def shortage (u : ℕ) (ρ : Tapes) := if enough u ρ then (0:ℝ) else 1

theorem shortage_bound (j : Pool) :
    (𝔼 ρ : Tapes, shortage u ρ) ≤ u * (1-1/(Fintype.card (Trail L d) : ℝ))^b := by
  calc
    _ ≤ 𝔼 ρ : Tapes, ∑ i, absent (block j i) ρ := by
      apply Finset.expect_le_expect
      intro ρ _
      unfold shortage
      split
      · exact Finset.sum_nonneg fun _ _ ↦ absent_nonneg _ _
      next h =>
        have hx : ¬ (∀ i, ∃ a ∈ block j i, survives ρ a) := fun he ↦ h (no_empty_block ρ he)
        push Not at hx
        obtain ⟨i,hi⟩ := hx
        have hu : absent (block j i) ρ = 1 := by
          refine Finset.prod_eq_one fun k _ ↦ ?_
          by_cases hk : k ∈ block j i
          · simp [hk,hi k hk]
          · simp [hk]
        exact hu.symm.le.trans (Finset.single_le_sum
          (f := fun l ↦ absent (block j l) ρ) (fun _ _ ↦ absent_nonneg _ _) (Finset.mem_univ i))
    _ = _ := by simp [Finset.expect_sum_comm,absent_mean,block_size]

theorem enough_frequent (hr : u * ((2*L+1)^d * t) ≤ n) :
    (𝔼 ρ : Tapes, shortage u ρ) ≤ u * small := by
  let j : Fin u × Fin ((2*L+1)^d * t) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hr)
  refine (shortage_bound (L := L) (d := d) j).trans ?_
  rw [trail_card,pow_mul]
  gcongr
  · exact pow_nonneg (sub_nonneg.mpr (div_le_self zero_le_one
      (by exact_mod_cast (show (1:ℕ) ≤ (2*L+1)^d from Nat.one_le_iff_ne_zero.mpr (by positivity))))) _
  · exact NativeCube.geometric _ (by positivity)

end

/-! ## Sampling a uniform full pattern while preserving free positions -/

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
variable {m d a : ℕ}
local notation "Tapes" => Tape n L d
local notation "small" => (1/2:ℝ)^t
variable {u b : ℕ}
open NativeSlice (Systematic Uniform)
open NativeCube (PullsBack)
open Parity (combine flipBy)
local notation "Draw" => Bits n × Tape n L d

noncomputable def spread (e : Fin u ↪ Fin n) (x : Bits u) : Bits n := fun j ↦
  if h : ∃ i, e i = j then x h.choose else false

theorem spread_wiring (e : Fin u ↪ Fin n) : Wiring (spread e) := by
  intro j
  by_cases h : ∃ i, e i = j
  · simpa only [spread,dite_eq_left h,id_eq] using Literal.bit h.choose id
  · simpa only [spread,dite_eq_right h] using Literal.const (n := u) false

theorem spread_at (e : Fin u ↪ Fin n) (i : Fin u) (x : Bits u) : spread e x (e i) = x i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [spread,dite_eq_left h,e.injective h.choose_spec]

noncomputable def draw (hn : u ≤ n) (ρ : Tapes) : Bits u → Bits n :=
  if h : enough u ρ then cascade ρ ∘ spread h.choose else spread (Fin.castLEEmb hn)

theorem draw_systematic (hn : u ≤ n) (ρ : Tapes) : Systematic (draw hn ρ) := by
  unfold draw
  split
  next h =>
    intro i
    exact ⟨h.choose i,fun x ↦ (run_free ρ _ (h.choose_spec i) _).trans (spread_at _ _ x)⟩
  · exact fun i ↦ ⟨_,spread_at _ i⟩

noncomputable def sample (hn : u ≤ n) (p : Draw) (x : Bits u) :=
  combine p.1 (draw hn p.2 x)

theorem sample_uniform (hn : u ≤ n) : Uniform (sample (L := L) (d := d) hn) := by
  intro F
  have he (ρ : Tapes) (x : Bits u) :
      (𝔼 s : Bits n, F (sample hn (s,ρ) x)) = 𝔼 s, F s := by
    apply Fintype.expect_equiv (flipBy (draw hn ρ x))
    intro s
    apply congrArg F
    funext i
    exact Bool.xor_comm _ _
  rw [← Finset.univ_product_univ,Finset.expect_product,NativeBias.swap_pair]
  conv_rhs => arg 2; ext; rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem sample_lift (G : Type) [AddCommGroup G] (hn : u ≤ n) (p : Draw) :
    PullsBack G (sample hn p) := by
  intro T
  obtain ⟨U,c,he⟩ := NativeSlice.systematic_lift G (draw_systematic hn p.2) T
  refine ⟨NativeHybrid.negate p.1 U,c - LeftoverHash.binarySubsetSum U p.1,fun x ↦ ?_⟩
  have h := NativeHybrid.subset_shift p.1 (draw hn p.2 x) U
  rw [he] at h
  rw [← add_sub_assoc]
  exact eq_sub_of_add_eq h

theorem xor_wiring (s : Bits n) : Wiring (combine s) :=
  fun i ↦ Literal.bit i (fun b ↦ s i ^^ b)

theorem sample_miss (hn : u ≤ n) (f : Fn) (s : Bits n) (ρ : Tapes) :
    miss t (f ∘ sample hn (s,ρ)) ≤
      miss t ((f ∘ combine s) ∘ cascade ρ) + shortage u ρ := by
  by_cases h : enough u ρ
  · rw [shortage,ite_eq_left h,add_zero]
    by_cases he : Short t ((f ∘ combine s) ∘ cascade ρ)
    · have hs : Short t (f ∘ sample hn (s,ρ)) := by
        have eq : sample hn (s,ρ) = combine s ∘ cascade ρ ∘ spread h.choose := by
          funext x
          simp [sample,draw,h]
        rw [eq]
        exact he.pull (spread_wiring _)
      simp [miss,he,hs]
    · rw [show miss t ((f ∘ combine s) ∘ cascade ρ) = 1 by simp [miss,he]]
      exact (miss_bounds _ _).2
  · rw [shortage,ite_eq_right h]
    exact le_add_of_nonneg_of_le (miss_bounds _ _).1 (miss_bounds _ _).2

theorem sample_short (hn : u ≤ n) (hr : u * ((2*L+1)^d * t) ≤ n)
    (hl : 0 < L) (hw : 8 * t ≤ L) (ht : 2 ≤ t)
    {f : Fn} (hf : Formula m d f) :
    (𝔼 p : Draw, miss t (f ∘ sample hn p)) ≤
      ((m:ℝ)+1)^d * small + u * small := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine le_trans (Finset.expect_le_expect (fun ρ _ ↦ sample_miss hn f s ρ)) ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (layers hl hw ht (hf.pull (xor_wiring s))) (enough_frequent hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
