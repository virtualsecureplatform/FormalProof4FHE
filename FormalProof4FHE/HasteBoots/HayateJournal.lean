module
public import FormalProof4FHE.HasteBoots.HayateAfter
public import FormalProof4FHE.HasteBoots.HayateLaw

@[expose] public section
/-!
# Recording the verifier's actual digest reads

Instrument a classical machine without changing its state or
choice of calls. Every hash-side answer has the full tape in
the machine. Only its leading digest is needed by the proof.
Repeated reads are retained.
-/
namespace FormalProof4FHE.HasteBoots.HayateJournal

open HayateProfiles (Tape)
open HayateClean (Work)
open HayateRandomTape (Table split)
open HayatePurification (Hash)
open HayateConsistency (Log agrees actual)
open HayateAfter (Machine run Event)
open HayateReversible (Circuit)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

abbrev State (X S : Type) := S × Log X

variable {D X R S : Type}

def tape (t : Table D X) : D → Tape := fun d => t (.inl d)

def digest (t : Table D X) : Hash X := fun x => (split (t (.inr x))).1

def record : Option (D ⊕ X) → Option Tape → Log X → Log X
  | some (.inr x),some y,L => ⟨x,(split y).1⟩ :: L
  | _,_,L => L

variable (m : Machine D X S) (t : Table D X) (s : S) (n : ℕ)

def track : Machine D X (State X S) where
  ask j z := m.ask j z.1
  advance j z y := (m.advance j z.1 y,record (m.ask j z.1) y z.2)

def start (s : S) : State X S := (s,[])

def result := run (track m) t (start s) n

theorem next :
    result m t s (n+1) =
      let z := result m t s n
      let a := m.ask n z.1
      (m.advance n z.1 (a.map t),record a (a.map t) z.2) := rfl

theorem same : (result m t s n).1 = run m t s n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [next,run]
    simp only [ih]

theorem length : (result m t s n).2.length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [next]
    dsimp only
    generalize m.ask i (result m t s i).1 = a
    rcases a with _|⟨x|x⟩
    · exact ih.trans i.le_succ
    · exact ih.trans i.le_succ
    exact Nat.succ_le_succ ih

theorem consistent : agrees (result m t s n).2 (digest t) := by
  induction n with
  | zero => rw [actual]; simp [result,run,start]
  | succ i ih =>
    rw [next]
    dsimp only
    rcases m.ask i (result m t s i).1 with _|⟨x|x⟩
    · exact ih
    · exact ih
    rw [actual] at ih ⊢
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    exact ih p h

theorem logged (x : X) :
    ⟨x,digest t x⟩ ∈ (result m t s n).2 ↔
      ∃ i < n, m.ask i (run m t s i) = some (.inr x) := by
  induction n with
  | zero => simp [result,run,start]
  | succ j ih =>
    rw [next]
    dsimp only
    rw [same]
    have h : (∃ i < j+1, m.ask i (run m t s i) = some (.inr x)) ↔
        m.ask j (run m t s j) = some (.inr x) ∨ ⟨x,digest t x⟩ ∈ (result m t s j).2 := by
      rw [ih]
      constructor
      · rintro ⟨i,hi,eq⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
        · exact .inl eq
        exact .inr ⟨i,lt,eq⟩
      rintro (eq|⟨i,lt,eq⟩)
      · exact ⟨j,by omega,eq⟩
      exact ⟨i,by omega,eq⟩
    rw [h]
    rcases m.ask j (run m t s j) with _|⟨y|y⟩
    · simp [record]
    · simp [record]
    by_cases hy : y = x
    · subst y
      simp [record,digest]
    simp [record,hy,Ne.symm hy]

theorem available (x : X) :
    HayateRecheck.table (result m t s n).2 x = some (digest t x) ↔
      ∃ i < n, m.ask i (run m t s i) = some (.inr x) := by
  rw [← logged,HayateRecheck.table]
  split
  · next h =>
    have eq := (HayateConsistency.actual _ _).mp (consistent m t s n) _ h.choose_spec
    change digest t x = h.choose at eq
    rw [eq]
    exact iff_of_true rfl h.choose_spec
  next h => exact iff_of_false (by simp) (fun yes => h ⟨_,yes⟩)

variable [DecidableEq X]

theorem cap (limit : n ≤ 2^40) : (loggedCells (result m t s n).2).card ≤ 2^65 :=
  (card_loggedCells_le_length _).trans ((length m t s n).trans (limit.trans (by decide)))

def trim (L : Log X) : Log X := L.take (2^40)

theorem bounded (L : Log X) : (loggedCells (trim L)).card ≤ 2^65 :=
  (card_loggedCells_le_length _).trans (by
    rw [trim,List.length_take]
    exact (min_le_left _ _).trans (by decide))

omit [DecidableEq X] in
theorem untouched (limit : n ≤ 2^40) : trim (result m t s n).2 = (result m t s n).2 :=
  List.take_of_length_le ((length m t s n).trans limit)

variable [Fintype D] [DecidableEq D] [Fintype X] [Fintype R] [DecidableEq R]
    (p : Circuit D X R) (q : ℕ) (init : Work D X R → S)

def chance (e : Event D X (State X S)) :=
  HayateAfter.chance (track m) p q (start ∘ init) n e

theorem unobserved (e : Event D X S) :
    chance m n p q init (fun f z => e f z.1) = HayateAfter.chance m p q init n e := by
  apply congrArg (HayateReversible.probability p q)
  funext f z
  exact congrArg (e f) (same m f (init z) n)

theorem mono {e g : Event D X (State X S)}
    (h : ∀ t z, e t (result m t (init z) n) → g t (result m t (init z) n)) :
    chance m n p q init e ≤ chance m n p q init g := HayateReversible.mono _ _ h

end
end FormalProof4FHE.HasteBoots.HayateJournal
