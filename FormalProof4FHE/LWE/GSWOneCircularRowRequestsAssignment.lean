import FormalProof4FHE.LWE.GSWOneCircularRowTransportSecurity

/-! # Choosing rows while keeping a supply of both secret bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowRequests
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (act Ready)
open RowTransport (Preserves Quiet Covers short failure)
open WordSwap (unequal)
open NativeWord (ones)

/-! ## Reserving one row of each bit value per LWE coordinate -/

section

variable {n u l t m q : ℕ}
local notation "K" => Bits n
local notation "Idx" => Fin n
local notation "Rows" => Fin u × Fin 1 × Bool ↪ Fin n
local notation "Pool" => Fin l × Bool ↪ Fin n

def Paired (s : K) (L : Rows) := ∀ i j b, s (L (i,j,b)) = b

theorem choose (s : K) (P : Pool) (h : u ≤ (ones (unequal P s)).card) :
    ∃ L : (Fin u × Fin 1 × Bool ↪ Fin n),
      Paired s L ∧ Set.range L ⊆ Set.range P := by
  obtain ⟨a,x,he,hf⟩ := WordSwap.choose P s h
  let z := fun t : Fin u × Fin 1 × Bool ↦ (a t.1,if t.2.2 then x t.1 else !(x t.1))
  have hz : Function.Injective z := by
    rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ h'
    obtain ⟨hi,hb⟩ := Prod.mk.inj h'
    have h₀ : i = i' := a.injective hi
    have h₁ : j = j' := Subsingleton.elim _ _
    subst i' j'
    cases b <;> cases b' <;> cases hx : x i <;> simp [hx] at hb ⊢
  let L : Fin u × Fin 1 × Bool ↪ Fin n := (⟨z,hz⟩ : _ ↪ _).trans P
  refine ⟨L,?_,?_⟩
  · intro i j b
    cases b
    · exact hf i
    exact he i
  rintro _ ⟨t,rfl⟩
  exact ⟨z t,rfl⟩

theorem ready (s : K) (L : Rows) (h : Paired s L) : Ready L s := by
  intro i he
  have hx := congrFun he 0
  change (s (L (i,0,false)) ^^ s (L (i,0,true))) = false at hx
  rw [h,h] at hx
  contradiction

def side (L : Rows) (b : Bool) : Fin u ↪ Fin n :=
  ⟨fun i ↦ L (i,0,b),fun _ _ h ↦ (Prod.mk.inj (L.injective h)).1⟩

theorem in_side (s : K) (L : Rows) (h : Paired s L) (b : Bool) (j : Idx)
    (hj : j ∈ Set.range L) (he : s j = b) : j ∈ Set.range (side L b) := by
  obtain ⟨⟨i,t,c⟩,rfl⟩ := hj
  rw [h] at he
  subst b
  rw [show t = 0 from Subsingleton.elim _ _]
  exact ⟨i,rfl⟩

/-- An injective assignment of u+1 distinct rows of one bit value
cannot use only the u reserved rows of that value. -/
theorem spare (s : K) (L : Rows) (h : Paired s L)
    (P : Fin (u+1) ↪ Fin n) (b : Bool) (hc : ∀ i, s (P i) = b) :
    ∃ i, P i ∉ Set.range L := by
  by_contra! hn
  choose f hf using fun i ↦ in_side s L h b _ (hn i) (hc i)
  have hi : Function.Injective f := by
    intro i j he
    apply P.injective
    rw [← hf i,← hf j,he]
  have hle := Fintype.card_le_of_injective f hi
  simp at hle

end

/-! ## Updating the assignment without changing previous answers -/

section

variable {n u l t m q : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Trace" => Fin t ↪ Fin n

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)

def Same (π : Perm) := ∀ j, s (π j) = s j

def Before (a b : Trace) (r : ℕ) := ∀ i : Fin t, i.val < r → a i = b i

def Available (a : Trace) (i : Fin t) (π : Perm) (j : Idx) :=
  s j = s (a i) ∧ (∀ h < i, a h ≠ j) ∧ π j ∉ Set.range L

noncomputable def candidates (a : Trace) (i : Fin t) (π : Perm) :=
  Finset.univ.filter (Available s L a i π)

noncomputable def pick (a : Trace) (i : Fin t) (π : Perm) : Idx :=
  let T := candidates s L a i π
  if h : T.Nonempty then T.min' h else a i

noncomputable def step (a : Trace) (i : Fin t) (π : Perm) : Perm :=
  (Equiv.swap (a i) (pick s L a i π)).trans π

theorem apply_step (a : Trace) (i : Fin t) (π : Perm) :
    step s L a i π (a i) = π (pick s L a i π) := by
  rw [step,Equiv.trans_apply,Equiv.swap_apply_left]

theorem pick_ok (a : Trace) (i : Fin t) (π : Perm) :
    s (pick s L a i π) = s (a i) ∧ ∀ h < i, a h ≠ pick s L a i π := by
  unfold pick
  dsimp only
  split
  next ht =>
    have he := (Finset.mem_filter.mp (Finset.min'_mem _ ht)).2
    exact ⟨he.1,he.2.1⟩
  exact ⟨rfl,fun h hh ↦ a.injective.ne hh.ne⟩

theorem fixed (a : Trace) (i : Fin t) (π : Perm) {h : Fin t} (hh : h < i) :
    step s L a i π (a h) = π (a h) := by
  rw [step,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (a.injective.ne hh.ne)
    ((pick_ok s L a i π).2 h hh)]

theorem preserves (a : Trace) (i : Fin t) (π : Perm) (hπ : Same s π) :
    Same s (step s L a i π) := by
  intro j
  rw [step,Equiv.trans_apply,hπ,Equiv.swap_apply_def]
  have he := (pick_ok s L a i π).1
  split
  · next hh => rw [hh,he]
  split
  · next hh => rw [hh,he]
  rfl

theorem prefix_step (a b : Trace) (i : Fin t) (π : Perm) (h : Before a b (i.val+1)) :
    step s L a i π = step s L b i π := by
  have hi := h i (Nat.lt_succ_self _)
  have ht : candidates s L a i π = candidates s L b i π := by
    ext j
    simp only [candidates,Finset.mem_filter,Available,hi]
    have hh : (∀ j' < i, a j' ≠ j) ↔ ∀ j' < i, b j' ≠ j := by
      refine forall_congr' fun c ↦ forall_congr' fun hc ↦ ?_
      rw [h c (by exact Nat.lt_succ_of_lt hc)]
    rw [hh]
  simp only [step,pick,hi,ht]

end

/-! ## Enough unrequested positions keep the reserved sources free -/

section

variable {n u l t m q : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Trace" => Fin t ↪ Fin n

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)

def Free (a : Trace) (P : Pool) := ∀ i, a i ∉ Set.range P

theorem enough (hL : Paired s L) (a : Trace) (i : Fin t) (π : Perm)
    (hπ : Same s π) (P : Pool) (ha : Free a P)
    (hP : u ≤ (ones (unequal P s)).card) :
    (candidates s L a i π).Nonempty := by
  obtain ⟨R,hR,hsub⟩ := choose s P hP
  let b := s (a i)
  let e := side R b
  have he (j : Fin u) : e j ∈ Set.range P := hsub ⟨(j,0,b),rfl⟩
  have hi : a i ∉ Set.range e := by
    rintro ⟨j,hj⟩
    exact ha i (hj ▸ he j)
  let f : Fin (u+1) ↪ Fin n :=
    ⟨Fin.cons (a i) e,Fin.cons_injective_iff.mpr ⟨hi,e.injective⟩⟩
  have hc (j : Fin (u+1)) : s (f j) = b := by
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact hR j 0 b
  have hf (j : Fin (u+1)) : ∀ h < i, a h ≠ f j := by
    intro h hh
    cases j using Fin.cases with
    | zero => exact a.injective.ne hh.ne
    | succ j =>
      change a h ≠ e j
      intro heq
      exact ha h (heq.symm ▸ he j)
  obtain ⟨j,hj⟩ := spare s L hL (f.trans π.toEmbedding) b
    (fun j ↦ (hπ (f j)).trans (hc j))
  exact ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc j,hf j,hj⟩⟩

theorem safe (hL : Paired s L) (a : Trace) (i : Fin t) (π : Perm)
    (hπ : Same s π) (P : Pool) (ha : Free a P)
    (hP : u ≤ (ones (unequal P s)).card) :
    step s L a i π (a i) ∉ Set.range L := by
  rw [apply_step]
  have ht := enough s L hL a i π hπ P ha hP
  have hw : pick s L a i π ∈ candidates s L a i π := by
    simp only [pick,dite_eq_left ht,Finset.min'_mem]
  exact (Finset.mem_filter.mp hw).2.2.2

end

/-! ## The assignment determined by a completed sequence of requests -/

section

variable {n u l t m q : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Trace" => Fin t ↪ Fin n

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)

theorem Before.mono {a b : Trace} {r w : ℕ} (h : Before a b w) (hw : r ≤ w) :
    Before a b r := fun i hi ↦ h i (hi.trans_le hw)

noncomputable def assign (a : Trace) : ℕ → Perm
  | 0 => Equiv.refl _
  | r+1 =>
    if h : r < t then step s L a ⟨r,h⟩ (assign a r) else assign a r

theorem assign_succ (a : Trace) (i : Fin t) :
    assign s L a (i.val+1) = step s L a i (assign s L a i.val) := by
  rw [assign,dite_eq_left i.isLt]

theorem assign_same (a : Trace) (r : ℕ) : Same s (assign s L a r) := by
  induction r with
  | zero => exact fun _ ↦ rfl
  | succ r ih =>
    rw [assign]
    split
    · exact preserves s L a _ _ ih
    exact ih

theorem assign_prefix (a b : Trace) (r : ℕ) (h : Before a b r) :
    assign s L a r = assign s L b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [assign,assign,ih (h.mono (Nat.le_succ _))]
    split
    · exact prefix_step s L a b _ _ h
    rfl

theorem permanent (a : Trace) (i : Fin t) (r : ℕ) (hi : i.val < r) :
    assign s L a r (a i) = assign s L a (i.val+1) (a i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : i.val = r
    · rw [he]
    have ht : i.val < r := by omega
    rw [assign]
    split
    · rw [fixed s L a _ _ (h := i) ht,ih ht]
    exact ih ht

theorem next_row (a b : Trace) (i : Fin t) (h : Before a b (i.val+1)) :
    assign s L a t (a i) = assign s L b t (a i) := by
  rw [permanent s L a i t i.isLt,assign_prefix s L a b _ h,h i (Nat.lt_succ_self _),
    permanent s L b i t i.isLt]

theorem protected_row (hL : Paired s L) (a : Trace) (i : Fin t)
    (P : Pool) (ha : Free a P) (hP : u ≤ (ones (unequal P s)).card) :
    assign s L a t (a i) ∉ Set.range L := by
  rw [permanent s L a i t i.isLt,assign_succ]
  exact safe s L hL a i _ (assign_same s L a _) P ha hP

end

end FormalProof4FHE.LWE.GSWOneCircular.RowRequests
