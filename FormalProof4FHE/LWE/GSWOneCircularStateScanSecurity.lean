import FormalProof4FHE.LWE.GSWOneCircularWideFormulaSecurity

/-! # Security for repeated scans with arbitrary state updates and free responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StateScan
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaEstimate
open FormulaTest (Runs Tests)
open DigitSlice (Observers Secure)
open OnePass GateExpansion
open WideFormula (Mixed Branch)

section

variable (k : ℕ) {α : Type}
local notation "Obs" => HelperEntropy.Observation k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "Tr" => Shape (dimension k) (count k) (width k)
local notation "Lab" => Slot (dimension k) (count k) (width k)
local notation "Fn" => HelperEntropy.Observation k → ℝ

/-! ## State updates reading the actual mask positions -/

/-- A step may consult the whole response vector and the previous
state. Its only additional input is a bit at the indicated mask address. -/
abbrev Step (α : Type) := Lab × (Body → α → Bool → α)

def next (X : Obs) (v : α) (p : Step k α) : α :=
  p.2 X.2 v (FormulaTest.bit p.1 X)

def scan (l : List (Step k α)) (init : Body → α) (X : Obs) : α :=
  l.foldl (next k X) (init X.2)

def attach (A : Tr) (l : List (Step k α)) : Tr :=
  l.foldl (fun B p ↦ .pair B (.read p.1)) A

def visits (l : List (Step k α)) (x : Lab) := (l.map Prod.fst).count x

theorem count_visits (l : List (Step k α)) (A : Tr) (x : Lab) :
    uses x (attach k A l) = uses x A + visits k l x := by
  induction l generalizing A with
  | nil => simp [attach,visits]
  | cons p l ih =>
    change uses x (attach k (.pair A (.read p.1)) l) = _
    rw [ih,uses,uses]
    by_cases h : x = p.1
    · subst x
      simp [visits,Nat.add_assoc,add_comm,add_left_comm]
    simp [visits,h,List.count_cons_of_ne (Ne.symm h)]

theorem run_next [Nontrivial α] {A : Tr} {f : Obs → α} (hf : Runs α A f) (p : Step k α) :
    Runs α (.pair A (.read p.1)) (fun X ↦ next k X (f X) p) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  let e := fun (_ : Body) (u : Bool) ↦ if u then a else b
  let d := fun v : α ↦ decide (v = a)
  have he (y : Body) (v : Bool) : d (e y v) = v := by cases v <;> simp [d,e,hab.symm]
  have h := hf.pair (Runs.read p.1 e) (fun y v w ↦ p.2 y v (d w))
  simpa only [he,next] using h

theorem run_from [Nontrivial α] (l : List (Step k α)) {A : Tr} {f : Obs → α}
    (hf : Runs α A f) :
    Runs α (attach k A l) (fun X ↦ l.foldl (next k X) (f X)) := by
  induction l generalizing A f with
  | nil => exact hf
  | cons p l ih => exact ih (run_next k hf p)

theorem realizes [Nontrivial α] (l : List (Step k α)) (init : Body → α)
    (out : Body → α → Bool) :
    Tests α (attach k .free l) (FormulaTest.accept out (scan k l init)) :=
  ⟨_,run_from k l (.free init),out,rfl⟩

/-! ## Finite programs and shared key access -/

/-- An oblivious mask read schedule with a bounded number of visits.
The initialization, every state transition and the final decision may
all be arbitrary functions of the responses. -/
def Program (r C : ℕ) (F : Fn) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (_ : Nontrivial δ) (l : List (Step k δ))
    (init : Body → δ) (out : Body → δ → Bool),
    Fintype.card δ ≤ 2^(C*(k+1)^3) ∧ (∀ x, visits k l x ≤ r) ∧
      F = FormulaTest.accept out (scan k l init)

theorem program {r C : ℕ} {F : Fn} (h : Program k r C F) (hk : 33*r ≤ k+1) :
    Branch k r 20 C F := by
  obtain ⟨δ,_,_,l,init,out,hc,hv,rfl⟩ := h
  refine WideFormula.of_reads k hc ?_ hk (realizes k l init out)
  intro x
  simpa only [count_visits,uses,zero_add] using hv x

theorem secure {r C : ℕ} (hr : 1 ≤ r) (D : Observers)
    (h : ∀ᶠ i in atTop, Mixed i (Program i r C) (D i))
    (χ : DigitSlice.Noises) : Secure χ D := by
  apply WideFormula.secure (C := C) (e := 20) hr
  filter_upwards [h,eventually_ge_atTop (33*r)] with i hi hh
  exact hi.map i fun _ hf ↦ program i hf (hh.trans (Nat.le_succ _))

theorem family : Operational.Reusable fresh ∧
    ∀ (r C : ℕ), 1 ≤ r → ∀ D : Observers,
      (∀ᶠ i in atTop, Mixed i (Program i r C) (D i)) → Secure fresh D :=
  ⟨Operational.native_correct,fun _ _ hr D h ↦ secure hr D h fresh⟩

theorem single_pass {C : ℕ} [Fintype α] [Nontrivial α] (hc : Fintype.card α ≤ 2^(C*(k+1)^3))
    (l : List (Step k α)) (hl : (l.map Prod.fst).Nodup)
    (init : Body → α) (out : Body → α → Bool) :
    Program k 1 C (FormulaTest.accept out (scan k l init)) :=
  ⟨α,inferInstance,inferInstance,l,init,out,hc,List.nodup_iff_count_le_one.mp hl,rfl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StateScan
