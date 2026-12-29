module
public import FormalProof4FHE.HasteBoots.HayateRustPrepared
public import FormalProof4FHE.HasteBoots.HayateRustOpening
public import FormalProof4FHE.HasteBoots.HayateFlow
public import FormalProof4FHE.HasteBoots.HayateSeeds

@[expose] public section
/-!
# Recover reserved-label separation from actual verifier call operands
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReservedLabels

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustSource
open HayateRustOpening (challenge)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {a c : Call α} {i n j k : Nat}
    {row : List Expr} {rows : List (List Expr)} {e : Expr} {t : Target} {r : Local α}
abbrev vector := "helper::transcript::impl::get_vec_challenge"
abbrev byteCall := "helper::transcript::impl::get_challenge_bytes"

def identity := HayateFlow.identity.map Fin.val
def seed := HayateSeeds.label.map Fin.val
def finish := (utf8 "classical child finish").map Fin.val

def Regular (v : Value α) :=
  v ≠ .bytes identity ∧ v ≠ .bytes seed ∧ v ≠ .bytes finish

/-- Two local wrappers forward their caller's label to a getter. -/
def argument : Target → Option Nat
  | .body i =>
    if i = extensionCoin.id then some 1 else if i = matrixPoint.id then some 3 else none
  | .foreign name =>
    if name = challenge ∨ name = vector ∨ name = byteCall then some 1 else none

def Uses (t : Target) (c : Call α) :=
  ∀ n, argument t = some n → Regular (c.arg n)

def safe (i : Nat) : Expr → Bool
  | .bytes xs => xs != identity && xs != seed && xs != finish
  | .arg n => argument (.body i) == some n
  | _ => false

def found (i n : Nat) (xs : List Expr) : Bool := xs[n]?.any (safe i)

theorem safe_value (given : Uses (.body i) a) (ok : safe i e = true) :
    Regular (eval m a r e) := by
  cases e <;> try cases ok
  · exact given _ (beq_iff_eq.mp ok)
  obtain ⟨pair,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨fun h => bne_iff_ne.mp f (Value.bytes.inj h),
    fun h => bne_iff_ne.mp g (Value.bytes.inj h),fun eq => bne_iff_ne.mp h (Value.bytes.inj eq)⟩

theorem skip (h : inputs m a r c n (e :: row)) : inputs m a r c (n+1) row := by
  cases e <;> first | exact h | exact h.2

theorem supplied (given : Uses (.body i) a) (ok : found i j row = true)
    (h : inputs m a r c k row) : Regular (c.arg (k+j)) := by
  induction row generalizing k j with
  | nil => simp [found] at ok
  | cons e es ih =>
    cases j with
    | zero =>
      have valid : safe i e = true := ok
      have actual : c.arg k = eval m a r e := by
        cases e <;> first | exact h.1 | cases valid
      rw [Nat.add_zero,actual]
      exact safe_value given valid
    | succ j =>
      rw [show k + (j+1) = k+1 + j by omega]
      exact ih ok (skip h)
theorem any_row (given : Uses (.body i) a) (ok : rows.all (found i j) = true)
    (h : alternatives m a r c rows) : Regular (c.arg j) := by
  induction rows with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    have first : inputs m a r c 0 x → Regular (c.arg j) := by
      intro h
      simpa using supplied given one h
    cases xs with
    | nil => exact first h
    | cons y ys => exact Or.elim h first (ih rest)

def valid (i : Nat) (s : Site) :=
  match argument s.target with
  | none => true
  | some n => s.operands.all (found i n)

theorem site {s : Site} (given : Uses (.body i) a)
    (ok : valid i s = true) (h : Bound m a r s j c) :
    Uses s.target c := by
  intro n slot
  rw [valid,slot] at ok
  exact any_row given ok h.2.2

def letters (ps : Plan) := ps.flatMap fun p => p.loop ++ p.must

theorem occurs {D : Type} {es : List (Event D)} {ps : Plan} (ord : Follows ps es) :
    ∀ z ∈ es, z.letter ∈ letters ps := by
  induction ord with
  | nil => simp
  | repeatCall _ here _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact List.mem_append_left _ (List.mem_append_left _ here)
    exact ih _ h
  | advance _ here _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact List.mem_append_left _ (List.mem_append_right _ here)
    exact List.mem_append_right _ (ih _ h)
def checked (i : Nat) :=
  (letters (library i).plan).all fun j => valid i ((library i).sites j)

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 65000 in
private theorem finite : (List.range 183).all checked = true := by decide +kernel

theorem all (i : Nat) : checked i = true := by
  by_cases h : i < 183
  · exact List.all_eq_true.mp finite _ (List.mem_range.mpr h)
  obtain ⟨q,rfl⟩ : ∃ q, i = q + 183 := ⟨i-183,by omega⟩
  exact List.all_eq_true.mp finite 0 (by simp)

theorem initial (s : HayateRustAccepted.Surface) (b : Bool) (a : Call α) :
    Uses (.body (HayateRustPrepared.entry s b)) a := by
  have no : argument (.body (HayateRustPrepared.entry s b)) = none := by
    cases b <;> cases s <;> decide +kernel
  intro n h
  rw [no] at h
  cases h

theorem forwarded {es : List (Line α S)} {e : Line α S}
    (given : Uses (.body i) a) (ord : Follows (library i).plan es)
    (member : e ∈ es)
    (assigned : Bound m a r ((library i).sites e.letter) e.letter e.data.call) :
    Uses ((library i).sites e.letter).target e.data.call :=
  site given (List.all_eq_true.mp (all i) _ (occurs ord e member)) assigned
end
end FormalProof4FHE.HasteBoots.HayateRustReservedLabels
