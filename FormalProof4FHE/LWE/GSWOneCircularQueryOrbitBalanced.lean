import FormalProof4FHE.LWE.GSWOneCircularQuerySingleSecurity

/-! # The coordinate permutations of a fixed balanced mask have noticeable probability -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryOrbit
open Filter Finset
open FreeSet (aux rounds)
open PrecisionBudget (span)
open QueryCharacter (small)

/-! ## Counting words with one fixed histogram -/

section

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

def fiber (X : I → A) (a : A) : Finset I := univ.filter fun i ↦ X i = a

def count (X : I → A) (a : A) := (fiber X a).card

def orbit (X : I → A) : Finset (I → A) := univ.filter fun Y ↦ count Y = count X

def Balanced (B : I → A) : Prop := ∀ a b, count B a ≤ count B b + 1

omit [DecidableEq I] in
theorem count_sum (X : I → A) : ∑ a, count X a = Fintype.card I := by
  unfold count fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [DecidableEq I] [Fintype A] in
theorem count_le (X : I → A) (a : A) : count X a ≤ Fintype.card I := card_le_univ _

theorem member {X Y : I → A} : Y ∈ orbit X ↔ count Y = count X := by simp [orbit]

omit [Fintype A] in
theorem update (X : I → A) (i : I) (b a : A) :
    count (Function.update X i b) a + (if X i = a then 1 else 0) =
      count X a + (if b = a then 1 else 0) := by
  have he (Y : I → A) : count Y a =
      (∑ j ∈ univ.erase i, if Y j = a then 1 else 0) + if Y i = a then 1 else 0 := by
    rw [sum_erase_add _ (fun j ↦ if Y j = a then 1 else (0:ℕ)) (mem_univ i),sum_boole,Nat.cast_id]
    rfl
  have hu : (∑ j ∈ univ.erase i, if Function.update X i b j = a then 1 else 0) =
      ∑ j ∈ univ.erase i, if X j = a then 1 else 0 := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,he X,hu,Function.update_self,add_right_comm]

omit [Fintype A] in
theorem same {X Y : I → A} {i j : I} (h : count Y = count X) (ht : Y j = X i) (b : A) :
    count (Function.update Y j b) = count (Function.update X i b) := by
  funext a
  apply Nat.add_right_cancel (m := if X i = a then 1 else 0)
  have hu := update Y j b a
  rw [ht,h] at hu
  rw [hu,update]

def marks (X : I → A) (a : A) := (orbit X).sigma (fun Y ↦ fiber Y a)

theorem marks_card (X : I → A) (a : A) : (marks X a).card = (orbit X).card * count X a := by
  rw [marks,card_sigma]
  calc
    _ = ∑ _Y ∈ orbit X, count X a :=
      sum_congr rfl fun Y hY ↦ congrFun (member.mp hY) a
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem marked {X Y : I → A} {a : A} {i : I} :
    (⟨Y,i⟩ : (_ : I → A) × I) ∈ marks X a ↔ count Y = count X ∧ Y i = a := by
  simp [marks,member,fiber]

def move (b : A) (p : (_ : I → A) × I) : (_ : I → A) × I :=
  ⟨Function.update p.1 p.2 b,p.2⟩

theorem compare (X : I → A) (i : I) (b : A) (h : count X b < count X (X i)) :
    (orbit X).card ≤ (orbit (Function.update X i b)).card := by
  have hn : X i ≠ b := by intro e; rw [e] at h; exact Nat.lt_irrefl _ h
  let Y := Function.update X i b
  have he : (marks X (X i)).card ≤ (marks Y b).card := by
    apply card_le_card_of_injOn (move b)
    · rintro ⟨U,j⟩ hj
      obtain ⟨hu,hj⟩ := marked.mp hj
      exact marked.mpr ⟨same hu hj b,Function.update_self ..⟩
    have hl : Set.LeftInvOn (move (I := I) (X i)) (move b) (marks X (X i)) := by
      rintro ⟨U,j⟩ hj
      have hu := (marked.mp hj).2
      simp [move,← hu]
    exact hl.injOn
  rw [marks_card,marks_card] at he
  have hd : count Y b = count X b + 1 := by simpa [hn,Y] using update X i b b
  exact Nat.le_of_mul_le_mul_right (he.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)

end

/-! ## Balanced words maximize the number of rearrangements -/

section

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

omit [DecidableEq I] in
theorem surplus {X B : I → A} (h : count X ≠ count B) : ∃ a, count B a < count X a := by
  by_contra! hn
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun a _ ↦ hn a)).mp
    ((count_sum X).trans (count_sum B).symm)
  exact h (funext fun a ↦ he a (mem_univ a))

def excess (B X : I → A) := ∑ a, (count X a - count B a)

theorem decrease (B X : I → A) (i : I) (b : A)
    (hi : count B (X i) < count X (X i)) (hb : count X b < count B b) :
    excess B (Function.update X i b) < excess B X := by
  have hn : b ≠ X i := by intro e; rw [e] at hb; omega
  apply sum_lt_sum
  · intro a _
    have ht := update X i b a
    by_cases h : b = a
    · subst a
      rw [ite_eq_left rfl] at ht
      omega
    rw [ite_eq_right h] at ht
    omega
  have ht := update X i b (X i)
  rw [ite_eq_right hn,ite_eq_left rfl] at ht
  exact ⟨X i,mem_univ _,by omega⟩

theorem maximal {B : I → A} (hb : Balanced B) (X : I → A) :
    (orbit X).card ≤ (orbit B).card := by
  induction hm : excess B X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases he : count X = count B
    · simp only [orbit,he,le_refl]
    obtain ⟨a,ha⟩ := surplus he
    obtain ⟨b,hl⟩ := surplus (Ne.symm he)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (fiber X a).card from Nat.zero_le _ |>.trans_lt ha)
    have hia := (mem_filter.mp hi).2
    rw [← hia] at ha
    have hlt : count X b < count X (X i) := by have := hb b (X i); omega
    apply (compare X i b hlt).trans
    exact ih _ ((decrease B X i b ha hl).trans_eq hm) _ rfl

theorem mass {B : I → A} (hb : Balanced B) :
    Fintype.card (I → A) ≤ (Fintype.card I + 1)^Fintype.card A * (orbit B).card := by
  let M := A → Fin (Fintype.card I+1)
  let f : (I → A) → M := fun X a ↦ ⟨count X a,Nat.lt_succ_of_le (count_le X a)⟩
  have ht (m : M) : (univ.filter (fun X ↦ f X = m)).card ≤ (orbit B).card := by
    by_cases hm : ∃ X, f X = m
    · obtain ⟨X,rfl⟩ := hm
      refine le_trans (card_le_card ?_) (maximal hb X)
      intro Y hY
      exact member.mpr (funext fun a ↦ congrArg Fin.val (congrFun (mem_filter.mp hY).2 a))
    simp [not_exists.mp hm]
  have hs := sum_le_sum (s := univ) fun m _ ↦ ht m
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,card_univ] at hs
  simpa only [mem_univ,filter_true,card_univ,M,
    Fintype.card_fun,Fintype.card_fin] using hs

end

/-! ## Matching equal symbols by their occurrence numbers -/

section

variable {I A : Type} [LinearOrder I] [Fintype I] [DecidableEq A]

def prior (X : I → A) (a : A) (i : I) := (fiber X a).filter fun j ↦ j < i

def rank (X : I → A) (a : A) (i : I) := (prior X a i).card

def Match (X B : I → A) (i j : I) :=
  X i = B j ∧ rank X (B j) i = rank B (B j) j

theorem earlier {X : I → A} {a : A} {i j : I} (hi : X i = a) (hl : i < j) :
    rank X a i < rank X a j := by
  apply card_lt_card
  have he : prior X a i ⊆ prior X a j := by
    intro l hh
    obtain ⟨hm,ht⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hm,lt_trans ht hl⟩
  exact (ssubset_iff_of_subset he).mpr ⟨i,by simp [prior,fiber,hi,hl],by simp [prior]⟩

theorem rank_lt {X : I → A} {a : A} {i : I} (hi : X i = a) :
    rank X a i < count X a := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,by simp [fiber,hi],by simp⟩

theorem unique {X : I → A} {a : A} {i j : I} (hi : X i = a) (hj : X j = a)
    (he : rank X a i = rank X a j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((earlier hi hl).ne he).elim
  · exact hl
  · exact ((earlier hj hl).ne he.symm).elim

theorem exists_rank (X : I → A) (a : A) {m : ℕ} (hm : m < count X a) :
    ∃ j, X j = a ∧ rank X a j = m := by
  let f : fiber X a → Fin (count X a) :=
    fun i ↦ ⟨rank X a i.val,rank_lt (mem_filter.mp i.property).2⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j he ↦ Subtype.ext (unique (mem_filter.mp i.property).2
      (mem_filter.mp j.property).2 (congrArg Fin.val he)),?_⟩
    rw [Fintype.card_coe,Fintype.card_fin]
    rfl
  obtain ⟨i,hi⟩ := hf.2 ⟨m,hm⟩
  exact ⟨i.val,(mem_filter.mp i.property).2,congrArg Fin.val hi⟩

theorem permute (X B : I → A) (hc : count X = count B) :
    ∃ e : Equiv.Perm I, ∀ i j, Match X B i j ↔ e i = j := by
  have hm (i : I) : ∃ j, B j = X i ∧ rank B (X i) j = rank X (X i) i := by
    apply exists_rank
    rw [← hc]
    exact rank_lt rfl
  choose f h₁ h₂ using hm
  have hi : Function.Injective f := by
    intro i j he
    have ht : X j = X i := by rw [← h₁ j,← h₁ i,he]
    apply unique rfl ht
    rw [← h₂ i,he,← ht,h₂]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
  refine ⟨e,fun i j ↦ ?_⟩
  change Match X B i j ↔ f i = j
  constructor
  · rintro ⟨he,hu⟩
    rw [← he] at hu
    exact unique (h₁ i) he.symm ((h₂ i).trans hu)
  rintro rfl
  exact ⟨(h₁ i).symm,by rw [h₁,h₂]⟩

end

/-! ## A canonical balanced mask formed by cycling through the residues -/

section

variable (d v : ℕ) [NeZero v]

def repeatMask (i : Fin d) : ZMod v := i.val

theorem frequency (a : ZMod v) :
    d/v ≤ count (repeatMask d v) a ∧ count (repeatMask d v) a ≤ d/v+1 := by
  constructor
  · have h (j : Fin (d/v)) : a.val + v*j.val < d :=
      calc
        _ < v + v*j.val := Nat.add_lt_add_right a.val_lt _
        _ = (j.val+1)*v := by ring
        _ ≤ d/v*v := Nat.mul_le_mul_right v j.isLt
        _ ≤ d := Nat.div_mul_le_self _ _
    let f : Fin (d/v) → Fin d := fun j ↦ ⟨_,h j⟩
    have hi : Function.Injective f := by
      intro j l he
      have ht := congrArg Fin.val he
      change a.val + v*j.val = a.val + v*l.val at ht
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos v) (Nat.add_left_cancel ht))
    rw [← Fintype.card_fin (d/v),← card_univ]
    apply card_le_card_of_injOn f _ hi.injOn
    intro j _
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [repeatMask,f]⟩
  let g : Fin d → Fin (d/v+1) := fun i ↦ ⟨i.val/v,
    Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  have hv (i : Fin d) (hi : i ∈ fiber (repeatMask d v) a) :
      a.val + v * (g i).val = i.val := by
    rw [← (mem_filter.mp hi).2,repeatMask,ZMod.val_natCast]
    exact Nat.mod_add_div _ _
  rw [← Fintype.card_fin (d/v+1),← card_univ]
  apply card_le_card_of_injOn g (fun i _ ↦ mem_univ _)
  intro i hi j hj he
  apply Fin.ext
  exact (hv i hi).symm.trans (by rw [he,hv j hj])

theorem balanced : Balanced (repeatMask d v) := by
  intro a b
  exact (frequency d v a).2.trans (Nat.succ_le_succ (frequency d v b).1)

end

/-! ## The balanced mask has inverse polynomial frequency up to permutation -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "L" => span k
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "K₀" => ((k+1:ℕ):ℝ)

def standard : Mask := repeatMask d (small k)

theorem canonical : Balanced (standard k) := balanced d (small k)

theorem quadratic (m : ℕ) (hm : 16 ≤ m) : 256*m^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

theorem few (hr : 16 ≤ r₀) : (d+1)^(small k) ≤ k+1 := by
  have hd := (GateGrowth.dimension_bound k hr).2
  have hv := (QueryCharacter.bounds k hr).2
  have hl : 2^r₀ ≤ L :=
    Nat.pow_log_le_self 2 (by have := (GateGrowth.span_large k hr).1; omega : L ≠ 0)
  calc
    _ ≤ (2^(2*r₀))^(128*r₀) := by
      exact (Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by positivity) hv)
    _ = 2^(256*r₀^2) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) ((quadratic _ hr).trans hl)
    _ ≤ k+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)

theorem density (hr : 16 ≤ r₀) {B : Mask} (hb : Balanced B) :
    Fintype.card (Mask) ≤ (k+1) * (orbit B).card := by
  have hi := mass hb
  rw [Fintype.card_fin,ZMod.card] at hi
  exact hi.trans (Nat.mul_le_mul_right _ (few k hr))

theorem recover (hr : 16 ≤ r₀) {B : Mask} (hb : Balanced B)
    {a : ℝ} (ha : 0 ≤ a) (F : (Mask) → ℝ)
    (he : ∀ X, F X = if count X = count B then a else 0) :
    a ≤ K₀ * (𝔼 X, F X) := by
  have hn : 0 < (Fintype.card (Mask):ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : (Fintype.card (Mask):ℝ) ≤ K₀ * (orbit B).card := by exact_mod_cast density k hr hb
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ hn]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left ht ha)
  unfold orbit
  exact le_of_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.QueryOrbit
