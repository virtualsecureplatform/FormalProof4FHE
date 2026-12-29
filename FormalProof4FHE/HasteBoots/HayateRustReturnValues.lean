module
public import FormalProof4FHE.HasteBoots.HayateRustIsolation

@[expose] public section
/-!
# Construct calls and collect the Rust return place as execution proceeds
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnValues

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustInstructions
open HayateRustSwitches HayateRustProjectTags HayateRustOutcomes
open HayateRustJumps HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustMachinePath
open HayateRustIsolation
open HayateRustMarshal (Powers Respects load store)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {a c : Call α} {i n k : Nat}
    {r : Register} {bank : Bank α} {model : Model α}
    {op : Instruction} {ret : Value α} {ref : SiteRef}
variable {g : OperandRule α} {pow : Powers α} {child next : Call α}
    {xs : List (Cell α)} {x : Cell α} {fn : Target}
/-- A result projection is a write to the return place of the current
frame. Its value is available at the marker, even if it depends on
earlier challenges. -/
def written (a : Call α) : Cell α → List (Value α)
  | .result v => [v]
  | .zeroResult v => if a.arg 6 = .word 0 then [v] else []
  | _ => []

def Fits (c : Call α) (vs : List (Value α)) := ∀ v ∈ vs, c.out = v

theorem Fits.nil (c : Call α) : Fits c [] := fun _ h => nomatch h

theorem Fits.append {vs us : List (Value α)} (h : Fits c (vs ++ us)) :
    Fits c vs ∧ Fits c us :=
  ⟨fun v hv => h v (List.mem_append_left _ hv),fun v hv => h v (List.mem_append_right _ hv)⟩

def firstFree : List (Cell α) → Bool
  | [] | .hole :: _ => true
  | _ => false

def privateInput : Target → Prop
  | .body j => detached j
  | .foreign _ => False

def Agrees (fn : Target) (a c : Call α) :=
  ∀ j, (privateInput fn → j ≠ 0) → a.arg j = c.arg j

def fill (pow : Powers α) (a : Call α) : List (Cell α) → Nat → Call α → Option (Call α)
  | [],_,c => some c
  | x :: xs,i,c => do
    let v ← load pow {a with out := x.value} (c.arg i) x
    fill pow a xs (i+1) (store c i v)

theorem supplied (hpow : Respects g pow) (six : a.arg 6 = c.arg 6)
    (run : load pow {a with out := x.value} ret x = some (child.arg n))
    (fits : Fits c (written a x)) : g.accepts c child n x := by
  have actual := HayateRustMarshal.read_slot hpow run
  cases x <;> try exact actual
  · exact fits _ List.mem_cons_self
  · intro zero
    rw [← six] at zero
    apply fits
    simp only [written,zero,ite_true,List.mem_singleton]

theorem supplied_args (hpow : Respects g pow) (six : a.arg 6 = c.arg 6)
    (run : fill pow a xs n child = some next)
    (fits : Fits c (xs.flatMap (written a))) :
    (∀ j, j < n → next.arg j = child.arg j) ∧ g.reads c next n xs := by
  induction xs generalizing n child with
  | nil => rw [fill] at run;cases run; exact ⟨fun _ _ => rfl,trivial⟩
  | cons x xs ih =>
    rw [fill] at run
    rw [List.flatMap_cons] at fits
    obtain ⟨v,loaded,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨early,ok⟩ := ih tail fits.append.2
    refine ⟨?_,supplied hpow six (ret := child.arg n) ?_ fits.append.1,ok⟩
    · intro j lt
      rw [early j (by omega)]
      simp [store,Nat.ne_of_lt lt]
    · rw [early n (by omega),loaded]
      simp [store]
theorem accepted (same : child.arg n = next.arg n) (ok : g.accepts c child n x) :
    g.accepts c next n x := by
  cases x <;> simp only [OperandRule.accepts,Cell.supplied,same] at ok ⊢ <;> exact ok

theorem later (h : Agrees fn child next) (positive : 0 < n)
    (ok : g.reads c child n xs) : g.reads c next n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨accepted (h n (fun _ => Nat.ne_of_gt positive)) ok.1,ih (by omega) ok.2⟩

theorem substituted (h : Agrees fn child next) (privateSlot : privateInput fn → firstFree xs = true)
    (ok : g.reads c child 0 xs) : g.reads c next 0 xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    refine ⟨?_,later h (by decide) ok.2⟩
    by_cases hidden : privateInput fn
    · have yes := privateSlot hidden
      cases x <;> first | trivial | cases yes
    exact accepted (h 0 (fun p => (hidden p).elim)) ok.1

def source (model : Model α) (i : Nat) (a : Call α) (bank : Bank α) (ref : SiteRef) :=
  (readArgs (HayateRustSource.registers i) a ref).map (compute model a bank (.fields []))

def target (i : Nat) (ref : SiteRef) := ((methods i).sites ref.letter).target

def prepare (pow : Powers α) (model : Model α) (i : Nat) (a : Call α)
    (bank : Bank α) (ref : SiteRef) (raw : Call α) :
    Option (Call α × List (Value α)) :=
  let cs := source model i a bank ref
  if privateInput (target i ref) → firstFree cs = true then
    (fill pow a cs 0 raw).map fun v => (v,cs.flatMap (written a))
  else none

theorem prepared {raw : Call α} {vs : List (Value α)} (hpow : Respects g pow)
    (equal : Matches i a c)
    (run : prepare pow model i a bank ref raw = some (child,vs))
    (matchChild : Agrees (target i ref) child next)
    (fits : Fits c vs) :
    g.reads c next 0 (source model i c bank ref) := by
  dsimp only [prepare] at run
  split at run
  · rename_i hidden
    obtain ⟨_,given,h⟩ := Option.map_eq_some_iff.mp run
    cases h
    have same : source model i a bank ref = source model i c bank ref := cells equal
    rw [← same]
    exact substituted matchChild hidden
      (supplied_args hpow (equal _ (by intro;decide)) given fits).2
  cases run

/-- Use the value of a projected write when one is available. -/
def finish (vs : List (Value α)) (fallback : Value α) : Option (Value α) :=
  let v := vs.head?.getD fallback
  if ∀ x ∈ vs, v = x then some v else none

theorem finished {vs : List (Value α)} {fallback : Value α}
    (h : finish vs fallback = some c.out) : Fits c vs := by
  dsimp only [finish] at h
  split at h
  · rename_i eq
    rw [Fits,← Option.some.inj h]
    exact eq
  cases h
end
end FormalProof4FHE.HasteBoots.HayateRustReturnValues
