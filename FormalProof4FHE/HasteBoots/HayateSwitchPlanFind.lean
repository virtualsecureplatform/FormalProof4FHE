module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanTable
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePlanEntries

@[expose] public section
/-! The cache lookups use slice Iter::find. Evaluate the extracted
comparison on each actual pair, and track where the mutable iterator
stops, including the first match among duplicate keys. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Plans
open NativeFields
open ConcreteNTTLimbArithmetic (Limb)
open ConcreteNTTGoldPlan (Plan)
open ConcreteNTTGoldTable (Table newTable)
open ConcreteNTTGoldCache (State getRoot getTable)
open ConcreteNTTCacheLookup (lookup)
open Source.Code (Entry Path Total)

variable {α : Type}

def entry (encode : α → V) (k : ℕ) (x : α) := Cell.pair (.word k) (encode x)

def entries (encode : α → V) (xs : List (ℕ × α)) (i : ℕ) : V :=
  match xs[i]? with
  | some (k,v) => entry encode k v
  | none => .empty

def vector (encode : α → V) (xs : List (ℕ × α)) : V :=
  .vector xs.length (entries encode xs)

def cached (encode : α → V) (d : ℕ) : Option α → V
  | some v => .present (entry encode d v)
  | none => .absent

def flag : V → Option Bool
  | .flag x => some x
  | _ => none

def compareKey (p : Body) (cap v : V) :=
  (Code.evaluate (Code.plain fun _ _ => none) p 1 [cap,.pair v .empty]).bind flag

def predicate (p : Body) (cap : V) (d : ℕ) :=
  ∀ (k : ℕ) (v : V), compareKey p cap (.pair (.word k) v) = some (decide (k = d))

theorem roots_test {cap : V} {d : ℕ} (h : cap.field 0 = .word d) :
    predicate Code.rootCompare cap d := by
  intro k v
  -- The environment is a struct, passed through a mutable receiver.
  cases cap <;> try cases h
  rename_i tag fields
  change fields 0 = .word d at h
  change flag (Cell.binary .eq (.word k) ((fields 0).deref _)) = _
  rw [h]
  rfl

theorem tables_test {cap : V} {d : ℕ} (h : cap.field 0 = .word d) :
    predicate Code.tableCompare cap d := by
  intro k v
  cases cap <;> try cases h
  rename_i tag fields
  change fields 0 = .word d at h
  change flag (Cell.binary .eq (.word k) ((fields 0).deref _)) = _
  rw [h]
  rfl

def walk (test : V → Option Bool) (f : ℕ → V) : ℕ → ℕ → Option (V × ℕ)
  | _,0 => some (.absent,0)
  | i,n+1 => do
    if ← test (f i) then some (.present (f i),1)
    else
      let (v,j) ← walk test f (i+1) n
      some (v,j+1)

def consumed (d : ℕ) : List (ℕ × α) → ℕ
  | [] => 0
  | (k,_)::xs => if k = d then 1 else consumed d xs + 1

theorem consumed_le (d : ℕ) (xs : List (ℕ × α)) : consumed d xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rcases a with ⟨k,x⟩
    rw [consumed,List.length_cons]
    split <;> omega

theorem walk_eq (encode : α → V) (xs : List (ℕ × α)) (f : ℕ → V) (i : ℕ)
    (p : Body) (cap : V) (d : ℕ) (test : predicate p cap d)
    (view : ∀ j, f (i+j) = entries encode xs j) :
    walk (compareKey p cap) f i xs.length =
      some (cached encode d (lookup xs d),consumed d xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨k,x⟩
    have hit : f i = entry encode k x := view 0
    rw [List.length_cons,walk,hit,entry,test,lookup,consumed]
    by_cases e : k = d
    · subst k
      simp only [decide_true,ite_true]
      rfl
    · have next := ih (i+1) fun j => by
        rw [Nat.add_assoc,Nat.add_comm 1 j,view]
        rfl
      simp only [decide_eq_false e,ite_eq_right e,Option.bind_eq_bind,Option.bind_some,
        Bool.false_eq_true,ite_false,next]

def find (p : Body) (n : ℕ) (f : ℕ → V) (cap : V) :=
  walk (compareKey p cap) f 0 n

theorem find_eq (encode : α → V) (xs : List (ℕ × α)) {p : Body} {cap : V} {d : ℕ}
    (test : predicate p cap d) :
    find p xs.length (entries encode xs) cap =
      some (cached encode d (lookup xs d),consumed d xs) :=
  walk_eq encode xs _ _ p cap d test fun j => by rw [Nat.zero_add]

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
