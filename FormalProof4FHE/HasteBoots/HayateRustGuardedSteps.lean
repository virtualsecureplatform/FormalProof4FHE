module
public import FormalProof4FHE.HasteBoots.HayateRustGuardedSites

@[expose] public section
/-!
# A normal edge supplies all index and divisor conditions of its target
-/
namespace FormalProof4FHE.HasteBoots.HayateRustGuardedSteps

open HayateRustMir HayateRustSource HayateRustSource.Assertions
open HayateRustSource.Words (Op Expr Write writes)
open HayateRustSource.Indexing (Access accesses)
open HayateRustGuardedSites (Guard condition operation access guards trigger constant covers edge)
open HayateRustWordEval (Lane safe)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d n pc : Nat} {bb : Block} {t : Test} {r : Register} {a : Access}
    {expr : Expr} {x y : Operand}
    {g : Guard} {check : Option Test} {r' : Register}
def word (r : Register) (x : Operand) := (HayateRustWordEval.read r x).toNat

def holds (r : Register) : Guard → Prop
  | .bound x y => word r x < word r y
  | .division y | .remainder y => word r y ≠ 0

def Ready (i j : Nat) (r : Register) := ∀ g ∈ guards i j, holds r g

theorem condition_iff : holds r (condition t) ↔ safe r t := by
  unfold condition safe
  cases t.kind <;> rfl

theorem literal (h : constant g = true) : holds r g := by
  unfold constant at h
  split at h
  · rename_i x y
    obtain ⟨lt,bound⟩ := of_decide_eq_true h
    change x % 2^64 < y % 2^64
    rw [Nat.mod_eq_of_lt (Nat.lt_trans lt bound),Nat.mod_eq_of_lt bound]
    exact lt
  · contradiction

theorem approved (matched : covers check g = true)
    (pass : ∀ t, check = some t → safe r t) : holds r g := by
  rcases Bool.or_eq_true_iff.mp matched with fixed|actual
  · exact literal fixed
  · obtain ⟨t,eq,rfl⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true actual)
    exact condition_iff.mpr (pass t eq)

theorem initial (top : i < count) : Ready i 0 r := by
  rw [Ready,HayateRustGuardedSites.entry top]
  exact fun _ h => nomatch h

theorem transfer (top : i < count) (mem : bb ∈ (methods i).blocks)
    (dst : j+1 ∈ HayateRustTagReads.successors bb.endOp)
    (pass : ∀ t, trigger i bb = some t → safe r t) : Ready i j r := by
  have h := HayateRustGuardedSites.checked top mem
  simp only [HayateRustGuardedSites.valid,Bool.and_eq_true] at h
  have all : (guards i j).all (covers (trigger i bb)) = true := List.all_eq_true.mp h.1.1.1 _ dst
  exact fun g hg => approved (List.all_eq_true.mp all g hg) pass

theorem Ready.index (h : Ready i j r) (member : a ∈ accesses i j) :
    word r a.index < word r a.length :=
  h (access a) (List.mem_append_left _ (List.mem_map.mpr ⟨a,member,rfl⟩))

theorem position (top : i < count) (mem : bb ∈ (methods i).blocks)
    (eq : HayateRustWordSites.expression i bb.number k = some expr)
    (op : operation expr = some g) : k = 0 ∧ g ∈ guards i bb.number := by
  obtain ⟨w,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  have loc := List.mem_of_find?_eq_some found
  have ordinal := beq_iff_eq.mp (List.find?_some (p := fun u : Write => u.ordinal == k) found)
  have h := HayateRustGuardedSites.checked top mem
  simp only [HayateRustGuardedSites.valid,Bool.and_eq_true] at h
  have first := List.all_eq_true.mp h.1.2 w loc
  simp only [op,Option.isNone_some,Bool.false_or,beq_iff_eq] at first
  exact ⟨ordinal.symm.trans first,List.mem_append_right _ (List.mem_filterMap.mpr ⟨w,loc,op⟩)⟩

theorem Ready.defined (h : Ready i bb.number r)
    (top : i < count) (mem : bb ∈ (methods i).blocks)
    (eq : HayateRustWordSites.expression i bb.number k = some expr)
    (start : k = 0 → r' = r) : HayateRustWordEval.defined r' expr := by
  have approved₀ : ∀ g, operation expr = some g → holds r' g := by
    intro g op
    obtain ⟨zero,loc⟩ := position top mem eq op
    rw [start zero]
    exact h _ loc
  cases expr with
  | constant => trivial
  | binary op x y =>
    cases op <;> try trivial
    · exact approved₀ (.division y) rfl
    · exact approved₀ (.remainder y) rfl

theorem same (ne : HayateRustGuardedSites.different d x = true)
    (change : ∀ n, n ≠ d → r' n = r n) : word r' x = word r x := by
  cases x with
  | literal => rfl
  | reg q =>
    have diff : d ≠ q := bne_iff_ne.mp ne
    simp only [word,HayateRustWordEval.read,change q (Ne.symm diff)]

theorem carry (untouched : HayateRustGuardedSites.different d a.index = true ∧
    HayateRustGuardedSites.different d a.length = true)
    (change : ∀ n, n ≠ d → r' n = r n)
    (bound : word r a.index < word r a.length) : word r' a.index < word r' a.length := by
  rw [same untouched.1 change,same untouched.2 change]
  exact bound
end
end FormalProof4FHE.HasteBoots.HayateRustGuardedSteps
