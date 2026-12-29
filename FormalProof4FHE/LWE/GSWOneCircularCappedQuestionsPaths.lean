import FormalProof4FHE.LWE.GSWOneCircularUniformFlagsSecurity

/-! # Stopping a discussion before any group exceeds its budget -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CappedQuestions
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits)
open InsideBudget (rows)

open NativeAux (combined)
open IntervalCover.Circuit.Gates.Decode (unpack)
open MaskBounds (Given Sandwich)

open GroupDialogs (Tree Local Count eval)
open FreshFactors (Same Separate)
open HighMasks (fill ReadsHigh)
open GroupReaders (Reads)
open PricedMasks (Rare)

/-! ## Stopping before the next question would exceed the allowance -/

section

variable {X I : Type} [DecidableEq I]
local notation "UnitProb" => Set.Icc (0:ℝ) 1

def asked (i : I) : Tree X I → X → ℕ
  | .emit _, _ => 0
  | .ask j f t u, x => (if j = i then 1 else 0) +
      if f x then asked i t x else asked i u x

def within (b : I → ℕ) (t : Tree X I) (x : X) := ∀ i, asked i t x ≤ b i

def debit (b : I → ℕ) (i : I) := fun j ↦ b j - if i = j then 1 else 0

def cut (p : UnitProb) : (I → ℕ) → Tree X I → Tree X I
  | _, .emit a => .emit a
  | b, .ask i f t u => if b i = 0 then .emit p
      else .ask i f (cut p (debit b i) t) (cut p (debit b i) u)

theorem counts (p : UnitProb) (t : Tree X I) (b : I → ℕ) (j : I) :
    Count j (cut p b t) ≤ b j := by
  induction t generalizing b with
  | emit => simp [cut,Count]
  | ask i f t u ht hu =>
    rw [cut]
    split
    · simp [Count]
    rw [Count]
    have hh := max_le (ht (debit b i)) (hu (debit b i))
    by_cases he : i = j
    · subst i
      simp only [debit,ite_true] at hh ⊢
      omega
    simpa [he,debit] using hh

theorem local_cut (p : UnitProb) (R : I → X → X → Prop) (t : Tree X I)
    (b : I → ℕ) (h : Local R t) : Local R (cut p b t) := by
  induction t generalizing b with
  | emit => simp [cut,Local]
  | ask i f t u ht hu =>
    rw [cut]
    split
    · trivial
    exact ⟨h.1,ht _ h.2.1,hu _ h.2.2⟩

theorem empty (b : I → ℕ) (i : I) (h : b i = 0)
    (f : X → Bool) (t u : Tree X I) (x : X) : ¬ within b (.ask i f t u) x := by
  intro he
  simpa [asked,h] using he i

theorem step (b : I → ℕ) (i : I) (h : b i ≠ 0)
    (f : X → Bool) (t u : Tree X I) (x : X) :
    within b (.ask i f t u) x ↔ within (debit b i) (if f x then t else u) x := by
  refine forall_congr' fun j ↦ ?_
  by_cases he : i = j
  · subst i
    cases hx : f x <;> simp [debit,asked,hx] <;> omega
  cases hx : f x <;> simp [debit,asked,hx,he]

theorem evaluate (p : UnitProb) (t : Tree X I) (b : I → ℕ) (x : X) :
    GroupDialogs.eval (cut p b t) x =
      if within b t x then GroupDialogs.eval t x else p.val := by
  induction t generalizing b with
  | emit => simp [cut,within,asked]
  | ask i f t u ht hu =>
    by_cases hh : b i = 0
    · simp [cut,hh,empty b i hh f t u x,GroupDialogs.eval]
    cases hx : f x <;> simp [cut,hh,step b i hh,GroupDialogs.eval,hx,ht,hu]

end

/-! ## Stopping a tree with a specified set of exceptional inputs -/

section

variable (k : ℕ)
local notation "Cols" => Finset (Fin (count k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "Rows" => Finset (Fin (dimension k))
local notation "allCols" => fun _ : Fin (count k) ↦ true
variable {m d b g : ℕ}

local notation "UnitProb" => Set.Icc (0:ℝ) 1
local notation "event" => HelperEntropy.Observation k → Prop

/-- The cap is tested on the actual path, once for each group. -/
def Protocol (F : Raw) (E : event) (m d b : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (C : I → Cols) (t : Tree (Obs) I),
    Fintype.card I ≤ m ∧ Separate k C ∧ (∀ i, (C i).card ≤ d) ∧
    Local (fun i ↦ Same k (C i)) t ∧
    (∀ X, E X ↔ ¬within (fun _ ↦ b) t X) ∧
      ∀ X, ¬E X → ac F X = GroupDialogs.eval t X

noncomputable def stop (F : Raw) (E : event) (a : Bool) : Raw :=
  fun X ↦ if E X then pure a else F X

theorem capped {F : Raw} {E : event} (h : Protocol k F E m d b) (a : Bool) :
    Reads k (stop k F E a) m d b := by
  obtain ⟨I,_,_,C,t,hm,hc,hd,hl,he,hf⟩ := h
  let p : UnitProb := ⟨if a then 1 else 0,by cases a <;> simp⟩
  refine ⟨I,inferInstance,inferInstance,C,cut p (fun _ ↦ b) t,hm,hc,hd,
    local_cut p _ t _ hl,counts p t _,?_⟩
  intro X
  rw [evaluate]
  by_cases hx : E X
  · have hn := (he X).mp hx
    cases a <;> simp [stop,hx,hn,NativeParity.accept,p]
  have hy := not_not.mp (mt (he X).mpr hx)
  simpa only [NativeParity.accept,hy,ite_true,stop,hx,ite_false] using hf X hx

def Conditional (T : Rows) (F : Raw) (E : event) (m d b : ℕ) :=
  ∀ y, Protocol k (F ∘ fill k T (allCols) y) (E ∘ fill k T (allCols) y) m d b

theorem before {T : Rows} {F : Raw} {E : event} (h : Conditional k T F E m d b) (a : Bool) :
    ReadsHigh k T (allCols) (stop k F E a) m d b := by
  intro y
  exact capped k (h y) a

noncomputable def chance (E : event) :=
  𝔼 X, if E X then (1:ℝ) else 0

theorem sandwich {T : Rows} {F : Raw} {E : event} (h : Conditional k T F E m d b)
    {e : ℝ} (he : chance k E ≤ e) : Sandwich k T F m d b e := by
  refine ⟨_,_,before k h false,before k h true,?_,?_⟩
  · intro X
    by_cases hx : E X
    · have hu : ac F X ∈ UnitProb :=
        ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
          probOutput_le_one).trans_eq ENNReal.toReal_one⟩
      simpa [stop,hx,NativeParity.accept] using hu
    simp [stop,hx,NativeParity.accept]
  rw [UniformCover.average,UniformCover.average,← Finset.expect_sub_distrib]
  refine le_trans (le_of_eq ?_) he
  apply Finset.expect_congr rfl
  intro X _
  by_cases hx : E X <;> simp [stop,hx,NativeParity.accept]

end

end FormalProof4FHE.LWE.GSWOneCircular.CappedQuestions
