import FormalProof4FHE.LWE.GSWOneCircularMaskFormulaCuts

/-! # Finite alphabet formulas with free access to the entire response vector -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaTest
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave
open MaskFormula

section

variable {q n m w : ℕ} [NeZero q] {α : Type}
local notation "L" => Slot n m w
local notation "Tr" => Shape n m w
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Body" => (Fin m → ZMod q)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Out" => BatchTranscript (ZMod q) n m → α
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)

/-! ## Unrestricted use of all response bits -/

def bit (x : L) (X : Raw) : Bool := (X.1 x.1 x.2.1).val.testBit x.2.2

/-- A finite alphabet formula. The entire vector of responses can be
consulted at every node, including the leaves. -/
inductive Runs (α : Type) : Tr → (Raw → α) → Prop where
  | free (f : Body → α) : Runs α .free (fun X ↦ f X.2)
  | read (x : L) (f : Body → Bool → α) : Runs α (.read x) (fun X ↦ f X.2 (bit x X))
  | pair {A B : Tr} {f g : Raw → α} (hf : Runs α A f) (hg : Runs α B g)
      (p : Body → α → α → α) : Runs α (.pair A B) (fun X ↦ p X.2 (f X) (g X))

def accept (p : Body → α → Bool) (f : Out) : Fn :=
  fun X ↦ if p X.2 (f X) then 1 else 0

def Tests (α : Type) (A : Tr) (F : Fn) : Prop :=
  ∃ f : Raw → α, Runs α A f ∧ ∃ p, F = accept p f

omit [NeZero q] in
theorem Tests.bounded {A : Tr} {F : Fn} (h : Tests α A F) : Bounded F := by
  obtain ⟨f,_,p,rfl⟩ := h
  intro X
  unfold accept
  split <;> norm_num

omit [NeZero q] in
theorem Tests.product [Nontrivial α] {A B : Tr} {F G : Fn} (hf : Tests α A F)
    (hg : Tests α B G) : Tests α (.pair A B) (F*G) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  obtain ⟨f,hf,p,rfl⟩ := hf
  obtain ⟨g,hg,u,rfl⟩ := hg
  refine ⟨_,hf.pair hg (fun y x z ↦ if p y x && u y z then a else b),
    fun _ x ↦ decide (x = a),?_⟩
  funext X
  cases hp : p X.2 (f X) <;> cases hu : u X.2 (g X) <;> simp [accept,hp,hu,hab.symm]

omit [NeZero q] in
theorem Runs.shift {A : Tr} {f : Out} (hf : Runs α A f) (y : Body) :
    Runs α A (fun X ↦ f (X.1,X.2+y)) := by
  induction hf with
  | free f => exact .free (fun b ↦ f (b+y))
  | read x f => exact .read x (fun b ↦ f (b+y))
  | pair _ _ p ha hb => exact ha.pair hb (fun b ↦ p (b+y))

omit [NeZero q] in
theorem Tests.shift {A : Tr} {F : Fn} (hf : Tests α A F) (y : Body) :
    Tests α A (moved F y) := by
  obtain ⟨f,hf,p,rfl⟩ := hf
  exact ⟨_,hf.shift y,fun b ↦ p (b+y),rfl⟩

/-! ## Translates and paired evaluations on the same tree -/

theorem bit_act (hq : q = 2^w) (j : Pos) (t : Fin w) (U : Rows) (x : L) (X : Raw) :
    bit x (act j t U X) =
      (bit x X ^^ decide (x.1 ∈ U ∧ x.2.1 = j ∧ x.2.2 = t)) := by
  by_cases h : x.1 ∈ U ∧ x.2.1 = j
  · rw [bit,act]
    simp only [h.2,MaskPrecision.at_row _ _ _ _ _ h.1,MaskPrecision.flip_bit hq t.isLt]
    simp [bit,h.1,h.2,Fin.val_inj,eq_comm]
  have hh : ¬ (x.1 ∈ U ∧ x.2.1 = j ∧ x.2.2 = t) := fun hn ↦ h ⟨hn.1,hn.2.1⟩
  simp [bit,act,MaskPrecision.elsewhere j t U X.1 h,hh]

theorem Runs.flip (hq : q = 2^w) {A : Tr} {f : Out} (hf : Runs α A f)
    (j : Pos) (t : Fin w) (U : Rows) : Runs α A (fun X ↦ f (act j t U X)) := by
  induction hf with
  | free f => exact .free f
  | read x f =>
    simp only [bit_act hq j t]
    exact .read x (fun y b ↦ f y (b ^^ decide (x.1 ∈ U ∧ x.2.1 = j ∧ x.2.2 = t)))
  | pair _ _ p ha hb => exact ha.pair hb p

omit [NeZero q] in
theorem Runs.zip {A : Tr} {f g : Out} (hf : Runs α A f) (hg : Runs α A g) :
    Runs (α × α) A (fun X ↦ (f X,g X)) := by
  induction hf generalizing g with
  | free f =>
    cases hg with
    | free g => exact .free (fun y ↦ (f y,g y))
  | read x f =>
    cases hg with
    | read _ g => exact .read x (fun y b ↦ (f y b,g y b))
  | pair _ _ p ha hb =>
    cases hg with
    | pair hg hh u =>
      exact (ha hg).pair (hb hh) (fun y b c ↦ (p y b.1 c.1,u y b.2 c.2))

theorem Tests.paired (hq : q = 2^w) {A : Tr} {F : Fn} (hf : Tests α A F)
    (j : Pos) (t : Fin w) (U V : Rows) : Tests (α × α) A (cross j t F U V) := by
  obtain ⟨f,hf,p,rfl⟩ := hf
  refine ⟨_,(hf.flip hq j t U).zip (hf.flip hq j t V),fun y b ↦ p y b.1 && p y b.2,?_⟩
  funext X
  cases hu : p X.2 (f (act j t U X)) <;> cases hv : p X.2 (f (act j t V X)) <;>
    simp only [cross,accept,show ∀ W, (act j t W X).2 = X.2 from fun _ ↦ rfl,hu,hv] <;> simp

/-! ## What passes through the edge of a cut -/

theorem Runs.fixed (hq : q = 2^w) {A : Tr} {f : Out} (hf : Runs α A f)
    {j : Pos} {t : Fin w} {T : Rows} (h : Limited A j t T 0)
    (X : Raw) (U : Rows) (hu : U ∈ T.powerset) : f (act j t U X) = f X := by
  induction hf with
  | free => rfl
  | read x f =>
    have hh : ¬ (x.1 ∈ U ∧ x.2.1 = j ∧ x.2.2 = t) := by
      rintro ⟨hi,hj,ht⟩
      have he : probe j t x.1 = x := by simp [probe,← hj,← ht]
      simpa [uses,he] using h x.1 (mem_powerset.mp hu hi)
    simp only [bit_act hq j t,decide_eq_false hh,Bool.xor_false]
    rfl
  | pair _ _ p ha hb =>
    have hl (i : Fin n) (hi : i ∈ T) := h i hi
    simp only [uses,Nat.le_zero,Nat.add_eq_zero_iff] at hl
    dsimp only
    rw [ha (fun i hi ↦ le_of_eq (hl i hi).1),hb (fun i hi ↦ le_of_eq (hl i hi).2)]
    rfl

theorem Tests.fixed (hq : q = 2^w) {A : Tr} {F : Fn} (hf : Tests α A F)
    {j : Pos} {t : Fin w} {T : Rows} (h : Limited A j t T 0)
    (X : Raw) (U : Rows) (hu : U ∈ T.powerset) : F (act j t U X) = F X := by
  obtain ⟨f,hf,p,rfl⟩ := hf
  simp only [accept,hf.fixed hq h X U hu]
  rfl

omit [NeZero q] in
theorem decompose {A B C : Tr} (hc : Cut A B C) {f : Out} (hf : Runs α A f) :
    ∃ (g : Out) (h : α → Out), Runs α B g ∧ (∀ a, Runs α C (h a)) ∧
      ∀ X, f X = h (g X) X := by
  induction hc generalizing f with
  | root => exact ⟨_,fun a _ ↦ a,hf,fun a ↦ .free (fun _ ↦ a),fun _ ↦ rfl⟩
  | left D _ ih =>
    cases hf with
    | @pair _ _ f d hf hd p =>
      obtain ⟨g,h,hg,hh,he⟩ := ih hf
      exact ⟨_,fun a X ↦ p X.2 (h a X) (d X),hg,fun a ↦ (hh a).pair hd p,
        fun X ↦ by simp only [he]⟩
  | right D _ ih =>
    cases hf with
    | @pair _ _ d f hd hf p =>
      obtain ⟨g,h,hg,hh,he⟩ := ih hf
      exact ⟨_,fun a X ↦ p X.2 (d X) (h a X),hg,fun a ↦ hd.pair (hh a) p,
        fun X ↦ by simp only [he]⟩

omit [NeZero q] in
theorem factors [Fintype α] {A B C : Tr} (hc : Cut A B C) {F : Fn} (hf : Tests α A F) :
    ∃ G H : α → Fn, (∀ a, Tests α B (G a)) ∧ (∀ a, Tests α C (H a)) ∧
      ∀ X, F X = ∑ a, G a X * H a X := by
  obtain ⟨f,hf,p,rfl⟩ := hf
  obtain ⟨g,h,hg,hh,he⟩ := decompose hc hf
  refine ⟨fun a ↦ accept (fun _ x ↦ decide (x = a)) g,fun a ↦ accept p (h a),
    fun _ ↦ ⟨_,hg,_,rfl⟩,fun a ↦ ⟨_,hh a,_,rfl⟩,?_⟩
  intro X
  simp only [accept,decide_eq_true_eq,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [he]

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaTest
