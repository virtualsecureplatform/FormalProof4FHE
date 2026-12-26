import FormalProof4FHE.LWE.GSWOneCircularDigitOwnerSecurity

/-! # Simulating an adaptive finite-state observer by a binary protocol -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitStream
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Sending the state of a streaming observer -/

section

variable {X Y S C U : Type} {b w : ℕ}

theorem swap {F : X → Y → ℝ} (h : Tree 1 b F) :
    Tree 1 b (fun y x ↦ F x y) := by
  induction h with
  | leaf p q hp hq =>
    simpa only [mul_comm] using (NativeSparse.Tree.leaf (a := 1) (b := _) q p hq hp)
  | left t _ _ hu hv => exact NativeSparse.Tree.right t hu hv
  | right t _ _ hu hv => exact NativeSparse.Tree.left t hu hv

theorem send (msg : X → Bits w) (F : (Bits w) → X → Y → ℝ) (h : ∀ i, Tree 1 b (F i)) :
    Tree 1 (b+w) (fun x y ↦ F (msg x) x y) := by
  induction w with
  | zero =>
    have he : ∀ x, msg x = (fun _ ↦ false) := fun _ ↦ Subsingleton.elim _ _
    simp only [he]
    exact h _
  | succ w ih =>
    let G := fun (d : Bool) x y ↦ F (Fin.cons d (fun i ↦ msg x i.succ)) x y
    have hg (d : Bool) : Tree 1 (b+w) (G d) :=
      ih (fun x i ↦ msg x i.succ) (fun m ↦ F (Fin.cons d m)) (fun _ ↦ h _)
    have he : (fun x y ↦ F (msg x) x y) =
        (fun x y ↦ if msg x 0 then G true x y else G false x y) := by
      funext x y
      have hm : Fin.cons (msg x 0) (fun i ↦ msg x i.succ) = msg x := by
        funext i
        cases i using Fin.cases <;> simp
      change F (msg x) x y = _
      conv => lhs; rw [← hm]
      cases msg x 0 <;> simp [G]
    rw [he]
    exact NativeSparse.Tree.left (fun x ↦ msg x 0) (hg true) (hg false)

theorem sendRight (msg : Y → Bits w) (F : (Bits w) → X → Y → ℝ)
    (h : ∀ i, Tree 1 b (F i)) : Tree 1 (b+w) (fun x y ↦ F (msg y) x y) :=
  swap (send msg (fun i y x ↦ F i x y) (fun i ↦ swap (h i)))

theorem encode [Fintype S] [Nonempty S] (hs : Fintype.card S ≤ 2^w) :
    ∃ (e : S → Bits w) (d : Bits w → S), ∀ s, d (e s) = s := by
  have hs' : Fintype.card S ≤ Fintype.card (Bits w) := by simpa using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs'
  exact ⟨e,Function.invFun e,Function.leftInverse_invFun e.injective⟩

theorem leftState [Fintype S] [Nonempty S] (hs : Fintype.card S ≤ 2^w)
    (msg : X → S) (F : S → X → Y → ℝ) (h : ∀ i, Tree 1 b (F i)) :
    Tree 1 (b+w) (fun x y ↦ F (msg x) x y) := by
  obtain ⟨e,d,he⟩ := encode hs
  simpa only [he] using send (fun x ↦ e (msg x)) (fun i ↦ F (d i)) (fun _ ↦ h _)

theorem rightState [Fintype S] [Nonempty S] (hs : Fintype.card S ≤ 2^w)
    (msg : Y → S) (F : S → X → Y → ℝ) (h : ∀ i, Tree 1 b (F i)) :
    Tree 1 (b+w) (fun x y ↦ F (msg y) x y) :=
  swap (leftState hs msg (fun i y x ↦ F i x y) (fun i ↦ swap (h i)))

end

/-! ## Finite-state observation with adaptive access to complete columns -/

section

variable {X Y S C U : Type} {b w : ℕ}

/-- A state includes the control location. A query can apply any function
to the current state and the entire symbol at the requested location.
Choosing no location terminates the run and emits a bounded score. -/
structure Machine (C U S : Type) where
  start : S
  ask : S → Option C
  update : S → U → S
  value : S → ℝ
  unit : ∀ s, |value s| ≤ 1

/-- A finite execution records all its visits, including repeated ones. -/
inductive Run (D : Machine C U S) (A : C → U) : S → List C → ℝ → Prop where
  | stop {s} (h : D.ask s = none) : Run D A s [] (D.value s)
  | read {s a L r} (h : D.ask s = some a) (t : Run D A (D.update s (A a)) L r) :
      Run D A s (a::L) r

/-- The part of a run before the next visit to c, or before termination. -/
inductive Segment (D : Machine C U S) (c : C) (B : C → U) : S → S → Prop where
  | stop {s} (h : D.ask s = none) : Segment D c B s s
  | hit {s} (h : D.ask s = some c) : Segment D c B s s
  | skip {s a p} (h : D.ask s = some a) (ha : a ≠ c)
      (t : Segment D c B (D.update s (B a)) p) : Segment D c B s p

variable (D : Machine C U S) (c : C) (B : C → U)

theorem unique {s p t : S} (h : Segment D c B s p) (g : Segment D c B s t) : p = t := by
  induction h generalizing t with
  | stop hs => cases g with
    | stop => rfl
    | hit hg => simp [hs] at hg
    | skip hg => simp [hs] at hg
  | hit hs => cases g with
    | stop hg => simp [hs] at hg
    | hit => rfl
    | skip hg ha => exact (ha (Option.some.inj (hg.symm.trans hs))).elim
  | skip hs ha _ ih => cases g with
    | stop hg => simp [hs] at hg
    | hit hg => exact (ha (Option.some.inj (hs.symm.trans hg))).elim
    | skip hg _ h' =>
      cases Option.some.inj (hg.symm.trans hs)
      exact ih h'

noncomputable def visit (s : S) : S :=
  if h : ∃ p, Segment D c B s p then h.choose else s

theorem visit_eq {s p : S} (h : Segment D c B s p) : visit D c B s = p := by
  have ht : ∃ t, Segment D c B s t := ⟨p,h⟩
  rw [visit,dite_eq_left ht]
  exact unique D c B ht.choose_spec h

variable [DecidableEq C]

theorem decompose {A : C → U} (he : ∀ a, a ≠ c → A a = B a)
    {s : S} {L : List C} {r : ℝ} (h : Run D A s L r) :
    ∃ p, Segment D c B s p ∧
      ((D.ask p = none ∧ D.value p = r ∧ L.count c = 0) ∨
        (D.ask p = some c ∧ ∃ K, Run D A (D.update p (A c)) K r ∧
          K.count c + 1 = L.count c)) := by
  induction h with
  | stop hs => exact ⟨_,.stop hs,.inl ⟨hs,rfl,by simp⟩⟩
  | @read s a L r hs h ih =>
    by_cases ha : a = c
    · subst a
      exact ⟨s,.hit hs,.inr ⟨hs,L,h,by simp⟩⟩
    obtain ⟨p,hp,ht⟩ := ih
    rw [he a ha] at hp
    exact ⟨p,.skip hs ha hp,by simpa [List.count_cons,ha] using ht⟩

end

/-! ## Two state messages per visit, with exact rejection on overflow -/

section

variable {X Y S C U : Type} {b w : ℕ}
variable [DecidableEq C] (D : Machine C U S) (c : C)

def finish (s : S) := if D.ask s = some c then 0 else D.value s

def nextState (s : S) (u : U) := if D.ask s = some c then D.update s u else s

noncomputable def simulate (B : C → U) (u : U) : ℕ → S → ℝ
  | 0, s => finish D c (visit D c B s)
  | h+1, s => simulate B u h (nextState D c (visit D c B s) u)

theorem accurate {A B : C → U} (he : ∀ a, a ≠ c → A a = B a)
    {s : S} {L : List C} {r : ℝ} (h : Run D A s L r) (v : ℕ) :
    simulate D c B (A c) v s = if L.count c ≤ v then r else 0 := by
  induction v generalizing s L r with
  | zero =>
    obtain ⟨p,hp,ht⟩ := decompose D c B he h
    rw [simulate,visit_eq D c B hp]
    rcases ht with ⟨hs,hv,hl⟩|⟨hs,K,_,hl⟩
    · simp [finish,hs,hv,hl]
    · simp [finish,hs,← hl]
  | succ v ih =>
    obtain ⟨p,hp,ht⟩ := decompose D c B he h
    rw [simulate,visit_eq D c B hp]
    rcases ht with ⟨hs,hv,hl⟩|⟨hs,K,hk,hl⟩
    · rw [nextState,ite_eq_right (by simp [hs]),ih (.stop hs)]
      simp [hv,hl]
    · rw [nextState,ite_eq_left hs,ih hk,← hl]
      simp

theorem protocol [Fintype S] (hs : Fintype.card S ≤ 2^w) (B : X → C → U)
    (u : Y → U) (v : ℕ) (s : X → S) :
    Tree 1 (v*(w+w)) (fun x y ↦ simulate D c (B x) (u y) v (s x)) := by
  let : Nonempty S := ⟨D.start⟩
  induction v generalizing s with
  | zero =>
    let p := fun x ↦ finish D c (visit D c (B x) (s x))
    have h (x) : |p x| ≤ 1 := by
      unfold p finish
      split
      · norm_num
      · exact D.unit _
    simpa only [simulate,p,mul_one] using
      (NativeSparse.Tree.leaf (a := 1) (b := 0*(w+w)) p (fun _ : Y ↦ 1) h (by simp))
  | succ v ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    simp only [simulate]
    refine leftState hs (fun x ↦ visit D c (B x) (s x))
      (fun t x y ↦ simulate D c (B x) (u y) v (nextState D c t (u y))) ?_
    intro t
    exact rightState hs (fun y ↦ nextState D c t (u y))
      (fun a x y ↦ simulate D c (B x) (u y) v a) (fun a ↦ ih (fun _ ↦ a))

theorem one_column [Fintype S] (hs : Fintype.card S ≤ 2^w) (v : ℕ)
    {I : Type} [Fintype I] [Nonempty I] (hi : Fintype.card I ≤ 2^b) (msg : X → I)
    (A : X → Y → C → U) (B : X → C → U) (R : I → Y → U)
    (hB : ∀ x y a, a ≠ c → A x y a = B x a) (hR : ∀ x y, A x y c = R (msg x) y)
    (F : X → Y → ℝ) (h : ∀ x y, ∃ L, Run D (A x y) D.start L (F x y) ∧
      (F x y ≠ 0 → L.count c ≤ v)) :
    Tree 1 (v*(w+w) + b) F := by
  have he : F = fun x y ↦ simulate D c (B x) (R (msg x) y) v D.start := by
    funext x y
    obtain ⟨L,hl,ht⟩ := h x y
    rw [← hR x y,accurate D c (hB x y) hl v]
    by_cases hf : F x y = 0
    · simp [hf]
    rw [ite_eq_left (ht hf)]
  rw [he]
  exact leftState hi msg (fun i x y ↦ simulate D c (B x) (R i y) v D.start)
    (fun i ↦ protocol D c hs B (R i) v _)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitStream
