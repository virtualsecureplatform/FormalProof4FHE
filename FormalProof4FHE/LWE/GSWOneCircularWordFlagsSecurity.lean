import FormalProof4FHE.LWE.GSWOneCircularWordFlagsLocal

/-! # Word queries on accepting paths with unrestricted flagged pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WordFlags
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeParity (offset)
open NativePatch (patch)
open NativeInterior (tagged)
open Switch.Slice (whole)
open NativeLibrary (Free)
open NativeWord (select)
open WordBudget (budget Split words_pos)
open SparseSelect (selected Restores allowance)
open DigitSchedule (Cheap)
open DigitSlice (Observers Secure)
open Finset

/-! ## Truncating an adaptive tree one column at a time -/

section
open WordBudget (fill)
open WordRectangle (Reads)

/-- An answer of `a` bits may be any function of one mask word.
The next question can depend on all earlier answers. -/
inductive Tree (n m q : ℕ) (Y : Type) where
  | done (y : Y)
  | ask (i : Fin n) (c : Fin m) (a : ℕ) (p : ZMod q → Fin (2^a))
      (next : Fin (2^a) → Tree n m q Y)

variable {n m q : ℕ} {Y : Type}
local notation "T" => Tree n m q Y
local notation "Raw" => BatchTranscript (ZMod q) n m

def Tree.eval (x : Raw) : T → Y
  | .done y => y
  | .ask i c _ p next => (next (p (x.1 i c))).eval x

def Tree.spent (j : Fin m) (x : Raw) : T → ℕ
  | .done _ => 0
  | .ask i c a p next =>
      (if j = c then a else 0) + (next (p (x.1 i c))).spent j x

def Tree.clipped (j : Fin m) (x : Raw) (b : ℕ) (t : T) (z : Y → Bool) : ℝ :=
  if t.spent j x ≤ b then if z (t.eval x) then 1 else 0 else 0

theorem Tree.reads (j : Fin m) (x : Raw) (b : ℕ) (t : T) (z : Y → Bool) :
    Reads n (ZMod q) b (fun v ↦ t.clipped j (fill j x v) b z) := by
  induction t generalizing b with
  | done y =>
    simp only [clipped,spent,zero_le,ite_true,Tree.eval]
    refine Reads.leaf (z := if z y then 1 else 0) ?_
    split <;> norm_num
  | ask i c a p next ih =>
    by_cases hj : j = c
    · subst c
      by_cases hb : a ≤ b
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
        have hh := Reads.query (b := r) (a := a) i p
          (fun y v ↦ (next y).clipped j (fill j x v) r z)
          (by simp) (fun y ↦ ih y r)
        simpa only [clipped,spent,Tree.eval,WordBudget.fill,ite_true,Nat.add_le_add_iff_left] using! hh
      have he (v : Fin n → ZMod q) : ¬ (Tree.ask i j a p next).spent j (fill j x v) ≤ b := by
        rw [spent,ite_eq_left rfl]
        omega
      simp only [clipped,ite_eq_right (he _)]
      apply Reads.leaf
      norm_num
    simpa only [clipped,spent,Tree.eval,WordBudget.fill,ite_eq_right hj,zero_add] using! ih (p (x.1 i c)) b

end

/-! ## Accepting paths alone determine the truncated test -/

section

variable (k : ℕ)
local notation "q" => modulus k
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "rawTest" f:arg => liftObserver (native k) (dimension k) (publicSamples k) f
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Col" => Fin (count k)
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))

local notation "Raw" => HelperEntropy.Observation k
local notation "Code" => Tree (dimension k) (count k) (modulus k)
  (Option (Finset (Triangle.Index (dimension k))))

/-- All responses are free. The tree may make unrestricted queries
outside tagged columns and on paths ending in rejection. -/
def Runs (H : Flags) (f : Fn) :=
  ∃ t : (Col → ZMod q) → Code, ∀ X : Raw,
    (t X.2).eval X = (if f (save X) then some (H (save X)) else none) ∧
    (f (save X) = true → ∀ c u z, Label c = some (u,z) → u ∉ H (save X) →
      (t X.2).spent c X ≤ WordBudget.budget k)

theorem Runs.check {H : Flags} {f : Fn} (h : Runs k H f) :
    Check k H f := by
  obtain ⟨t,ht⟩ := h
  intro c u z hc test X
  let z' : Option (Graph) → Bool
    | some G => (!decide (u ∈ G)) && test G
    | none => false
  let F := selected k H f (fun G ↦ (!decide (u ∈ G)) && test G)
  have he (Y : Raw) : NativeParity.accept (rawTest (tap F)) Y =
      (t Y.2).clipped c Y (WordBudget.budget k) z' := by
    obtain ⟨hr,hb⟩ := ht Y
    rw [Tree.clipped,hr]
    by_cases hf : f (save Y) = true
    · by_cases hu : u ∈ H (save Y)
      · simp [NativeParity.accept,liftObserver,F,SparseSelect.selected,hf,z',hu]
      have hh := hb hf c u z hc hu
      cases hz : test (H (save Y)) <;>
        simp [NativeParity.accept,liftObserver,F,SparseSelect.selected,hf,hu,hh,z',hz]
    simp [NativeParity.accept,liftObserver,F,SparseSelect.selected,hf,z']
  change WordRectangle.Form _ (fun v ↦ NativeParity.accept (rawTest (tap F))
    (WordBudget.fill c X v))
  simp_rw [he]
  exact ((t X.2).reads c X (WordBudget.budget k) z').form

end

/-! ## Adaptive word queries with exceptions under binary LWE -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "S" => StoredParity.Circuit.wires k

/-- A different tree and set of flags is allowed for every coin choice. -/
def Adaptive (a d n r : ℕ) (F : offer) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ H : Flags, Cheap k H r ∧ Runs k H (f i) ∧
      ∀ x, f i x = true →
        SparseCover.Few (SparseCover.size d (allowance a k)) (allowance a k) (H x)) ∧
    ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (a : ℕ) (P J : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, SparseCover.size (d (atRoot i)) (allowance a i) ≤ dimension i ∧
      Adaptive i a (d (atRoot i)) (P.eval i) (J.eval i) (F i)) :
    Secure fresh F := by
  refine SparseSelect.flagged d hd hl a P J WordBudget.error
    (Eventually.of_forall nonnegative) WordBudget.error_small F ?_
  filter_upwards [h,eventually_ge_atTop (2^15)] with i hi hk
  obtain ⟨hs,I,hI,w,f,hw,ht,hf,hx⟩ := hi
  refine ⟨hs,I,hI,w,f,hw,ht,?_,hx⟩
  intro j
  obtain ⟨hc,H,hg,hr,hh⟩ := hf j
  exact ⟨hc,H,hg,(hr.check i).restores i (hk.trans (Nat.le_succ _)),hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WordFlags
