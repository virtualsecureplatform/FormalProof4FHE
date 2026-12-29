module
public import FormalProof4FHE.HasteBoots.HayateRustAtFrame
public import FormalProof4FHE.HasteBoots.HayateRustSource.Receivers

@[expose] public section
/-!
# Checked finite languages of local calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPaths

open HayateRustFlow HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type}
def marks : Action → List Nat
  | .visit j | .predicate j _ | .call j _ => [j]
  | _ => []

theorem letters (b : Bool) (x : α) (a : Action) :
    (emit b x a).map Event.letter = marks a := by cases a <;> rfl

def consume (prefixes : List Nat) (ws : List (List Nat)) :=
  ws.filterMap (fun w => if w.take prefixes.length = prefixes then some (w.drop prefixes.length) else none)

theorem suffix {u v : List Nat} {ws : List (List Nat)} (h : v ∈ consume u ws) :
    u ++ v ∈ ws := by
  obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp h
  split at eq
  next same =>
    cases Option.some.inj eq
    have eq' : u ++ List.drop u.length w = w :=
      (congrArg (· ++ List.drop u.length w) same.symm).trans (List.take_append_drop _ _)
    rw [eq']
    exact hw
  contradiction

/-- The depth only limits the checker. An unresolved branch, including
    a back edge at the fuel limit, fails the check. -/
def check (g : Graph) : Nat → Nat → List (List Nat) → Bool
  | 0, _, _ => false
  | n+1, pc, ws =>
    (pc != 0 || ws.contains []) &&
    g.all (fun e => e.src != pc || check g n e.dst (consume (marks e.act) ws))
theorem member {g : Graph} {pc : Nat} {s : Store} {es : List (Event α)}
    (path : Path g pc s es) {fuel : Nat} {ws : List (List Nat)}
    (ok : check g fuel pc ws = true) : es.map Event.letter ∈ ws := by
  induction path generalizing fuel ws with
  | halt =>
    cases fuel <;> simp [check] at ok ⊢
    exact ok.1
  | @step e s t choose d mem pre tail ih =>
    cases fuel with
    | zero => cases ok
    | succ n =>
      have all := (Bool.and_eq_true_iff.mp ok).2
      have edge := List.all_eq_true.mp all e mem
      simp only [bne_self_eq_false, Bool.false_or] at edge
      have h := ih edge
      rw [List.map_append,letters]
      exact suffix h

theorem accepts {g : Graph} {es : List (Event α)} {ws : List (List Nat)}
    (h : Accepts g es) (ok : check g 45 1 ws = true) :
    es.map Event.letter ∈ ws := by
  obtain ⟨_,path⟩ := h
  exact member path ok
theorem profile_paths {es : List (Event α)} (h : Accepts (library profileHash.id).code es) :
    es.map Event.letter ∈ [[1,4,6,8],[2,5,7,8],[3,8]] :=
  accepts h (by decide +kernel)

theorem matrix_path {es : List (Event α)} (h : Accepts (library matrixDigest.id).code es) :
    es.map Event.letter = [1,2,3,4] := by
  apply List.mem_singleton.mp
  exact accepts h (by decide +kernel)

theorem internal_path {es : List (Event α)} (h : Accepts (library internalNode.id).code es) :
    es.map Event.letter = [1,2,3,4,5,6] := by
  apply List.mem_singleton.mp
  exact accepts h (by decide +kernel)

def fixedIds := [plainDigest.id,liftDigest.id,extensionFixed.id,
  helper97.id,helper106.id,helper112.id,helper116.id,helper117.id]

theorem fixed_paths {es : List (Event α)} {i : Nat}
    (which : i ∈ fixedIds) (h : Accepts (library i).code es) :
    es.map Event.letter ∈ [[1,2,3,5],[1,4,3,5]] := by
  apply accepts h
  exact List.all_eq_true.mp (show fixedIds.all
    (fun k => check (library k).code 45 1 [[1,2,3,5],[1,4,3,5]]) = true
    by decide +kernel) i which
end
end FormalProof4FHE.HasteBoots.HayateRustPaths
