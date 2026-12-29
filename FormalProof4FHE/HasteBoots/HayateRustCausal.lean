module
public import FormalProof4FHE.HasteBoots.HayateRustArchive

@[expose] public section
/-!
# Synthesis of a strategy from causal interaction histories
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCausal

open InputIndexedOracle (Input World shake)
open HayateWire (contents Bounded)
open HayateArchive (book page)
open HayateXofReader (Verifier run)
open HayateCallList (asked)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {A R : Type}
/-- A history determines the next operation, including termination.
The reply to that operation is excluded from the comparison. -/
abbrev Hist (A R : Type) := List (A × R)
abbrev Language (A R : Type) := Hist A R → Prop

def current (xs : Hist A R) : Option A := xs.head?.map Prod.fst

def Causal (runs : Language A R) :=
  ∀ past x y, runs (past ++ x) → runs (past ++ y) → current x = current y

def program (runs : Language A R) (past : Hist A R) :=
  if h : ∃ xs, runs (past ++ xs) then current h.choose else none

def Admits (p : Hist A R → Option A) (xs : Hist A R) :=
  ∀ past suffix, xs = past ++ suffix → p past = current suffix

theorem Causal.admits {runs : Language A R} (h : Causal runs) {xs : Hist A R}
    (yes : runs xs) : Admits (program runs) xs := by
  rintro past suffix rfl
  have ok : ∃ ys, runs (past ++ ys) := ⟨suffix,yes⟩
  rw [program,dite_eq_left ok]
  exact h _ _ _ ok.choose_spec yes

theorem deterministic {runs : Language A R} (p : Hist A R → Option A)
    (admits : ∀ xs, runs xs → Admits p xs) : Causal runs := by
  intro past x y hx hy
  exact (admits _ hx past x rfl).symm.trans (admits _ hy past y rfl)

theorem criterion (runs : Language A R) :
    Causal runs ↔ ∃ p, ∀ xs, runs xs → Admits p xs :=
  ⟨fun h => ⟨_,fun _ => h.admits⟩,fun ⟨p,h⟩ => deterministic p h⟩

theorem restrict {u v : Language A R} (h : Causal v) (subset : ∀ xs, u xs → v xs) :
    Causal u := fun _ _ _ x y => h _ _ _ (subset _ x) (subset _ y)

variable {m i j : ℕ} {S T : Type} {v : Verifier m S} {u : Verifier m T}
    {w : World} {s : S} {t : T}

def addresses (v : Verifier m S) (w : World) (s : S) : ℕ → List (Bounded m)
  | 0 => []
  | i+1 => addresses v w s i ++ (v.ask i (run v w s i)).toList

theorem inputs : (addresses v w s i).map contents = asked v w s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [addresses,asked,List.map_append,ih]
    cases v.ask i (run v w s i) <;> rfl

theorem entries : book v w s i =
    (addresses v w s i).map (fun x => (x,page (shake w (contents x)))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [HayateArchive.next,addresses,List.map_append,ih]
    cases v.ask i (run v w s i) <;> rfl

theorem same (eq : asked v w s i = asked u w t j) : book v w s i = book u w t j := by
  rw [← inputs,← inputs] at eq
  have addressesEq := List.map_injective_iff.mpr HayateFramed.uniqueBytes eq
  rw [entries,entries,addressesEq]
end
end FormalProof4FHE.HasteBoots.HayateRustCausal
