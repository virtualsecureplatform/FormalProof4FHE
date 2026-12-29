module
public import FormalProof4FHE.HasteBoots.HayateCosts

@[expose] public section
/-!
# An ordered verifier with per-call error bounds

The index is the list of calls in execution order. A false entry
requires the smaller error bound. A continuation receives exactly
one raw response, so the current local test cannot depend on it.
A verifier may compute with the entire prefix when choosing its next
request. The test is an annotation used in the proof only.
-/
namespace FormalProof4FHE.HasteBoots.HayateScript

open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateChecks HayateCosts
open scoped Classical
noncomputable section

set_option maxHeartbeats 450000
set_option maxRecDepth 16000

inductive Script (A : Type) : List Bool → Type where
  | done (x : A) : Script A []
  | ask {b : Bool} {bs : List Bool} (t : Test) (bound : b = false → light t.bad)
      (next : Tape → Script A bs) : Script A (b :: bs)

variable {A B : Type} {bs cs : List Bool} {log : Log}

namespace Script

def bind {bs : List Bool} (p : Script A bs) (f : A → Script B cs) : Script B (bs ++ cs) :=
  match p with
  | .done x => f x
  | .ask t limit next => .ask t limit (fun raw => (next raw).bind f)

def map {bs : List Bool} (p : Script A bs) (f : A → B) : Script B bs :=
  match p with
  | .done x => .done (f x)
  | .ask t limit next => .ask t limit (fun raw => (next raw).map f)

def wide (t : Test) : Script Tape [true] := .ask t (by simp) .done

def narrow (t : Test) (limit : light t.bad) : Script Tape [false] :=
  .ask t (fun _ => limit) .done

def small (bad : K → Prop) (count : (Finset.univ.filter bad).card ≤ 2^88) :
    Script Tape [false] :=
  narrow (.field _ (count.trans (by decide))) (HayateCosts.field _ count)

def run {bs : List Bool} (p : Script A bs) (raw : List Tape) : A :=
  match p with
  | .done x => x
  | .ask _ _ next => (next (raw.headD 0)).run raw.tail

/-- Only previous responses may be needed to determine this test. -/
def current {bs : List Bool} (p : Script A bs) (past : List Tape) : Test :=
  match p with
  | .done _ => .skip
  | .ask t _ next =>
    match past with
    | [] => t
    | x :: xs => (next x).current xs

theorem current_light (p : Script A bs) (past : List Tape)
    (h : bs[past.length]? = some false) : light (p.current past).bad := by
  induction p generalizing past with
  | done => simp at h
  | ask t limit next ih =>
    cases past with
    | nil =>
      simp at h
      exact limit h
    | cons x xs =>
      exact ih x xs (by simpa using h)

end Script

/-- Every draw used along the actual path is present in the log. -/
inductive Runs (log : Log) : {bs : List Bool} → Script A bs → A → Prop where
  | done (x : A) : Runs log (.done x) x
  | ask {b : Bool} {bs : List Bool} (t : Test) (bound : b = false → light t.bad)
      (next : Tape → Script A bs) (raw : Tape) {x : A}
      (seen : log raw t.bad) (cont : Runs log (next raw) x) : Runs log (.ask t bound next) x

namespace Runs

theorem bind {p : Script A bs} {f : A → Script B cs} {y : B}
    (h : Runs log (p.bind f) y) : ∃ x, Runs log p x ∧ Runs log (f x) y := by
  induction p with
  | done x => exact ⟨x,.done x,h⟩
  | ask t limit next ih =>
    rw [Script.bind] at h
    cases h with
    | ask _ _ _ raw seen cont =>
      obtain ⟨x,hx,hy⟩ := ih raw cont
      exact ⟨x,.ask t limit next raw seen hx,hy⟩

theorem map {p : Script A bs} {f : A → B} {y : B}
    (h : Runs log (p.map f) y) : ∃ x, Runs log p x ∧ y = f x := by
  induction p with
  | done x =>
    rw [Script.map] at h
    cases h
    exact ⟨x,.done x,rfl⟩
  | ask t limit next ih =>
    rw [Script.map] at h
    cases h with
    | ask _ _ _ raw seen cont =>
      obtain ⟨x,hx,hy⟩ := ih raw cont
      exact ⟨x,.ask t limit next raw seen hx,hy⟩

theorem wide {t : Test} {raw : Tape} (h : Runs log (.wide t) raw) : log raw t.bad := by
  cases h with
  | ask _ _ _ _ seen cont => cases cont; exact seen

theorem narrow {t : Test} {limit : light t.bad} {raw : Tape}
    (h : Runs log (.narrow t limit) raw) : log raw t.bad := by
  cases h with
  | ask _ _ _ _ seen cont => cases cont; exact seen

theorem small {bad : K → Prop} {count : (Finset.univ.filter bad).card ≤ 2^88} {raw : Tape}
    (h : Runs log (.small bad count) raw) : log raw (draw bad) :=
  narrow h

theorem replay (p : Script A bs) (xs : List Tape) (len : xs.length = bs.length)
    (seen : ∀ i : Fin xs.length, log xs[i.val] (p.current (xs.take i.val)).bad) :
    Runs log p (p.run xs) := by
  induction p generalizing xs with
  | done x => exact .done x
  | ask t limit next ih =>
    cases xs with
    | nil => simp at len
    | cons raw xs =>
      refine .ask t limit next raw (seen ⟨0,by simp⟩) (ih raw xs (by simpa using len) ?_)
      intro i
      simpa only [List.take_succ_cons, List.getElem_cons_succ,Script.current] using
        seen ⟨i.val+1,by simp⟩

end Runs

end
end FormalProof4FHE.HasteBoots.HayateScript
