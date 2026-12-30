module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCapture

@[expose] public section
/-!
# Match monitored operations with the actual Rust instructions, including two-phase calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcInteractions

open HayateRustUllbc
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcPhases (Phase phases Action ending invocation localStep)
open HayateRustUllbcBlock (beforeExit flush)
open HayateRustUllbcProjection (Hook Layout assignment statements lower callee regular terminator)
open HayateRustUllbcSchedule (schedule Group)
open HayateRustUllbcWords (kept)
open HayateRustSource (releaseLayout siteHooks)
open HayateRustWordFlow (calls)
open HayateRustMir (Callee Statement SiteRef Poll Instruction Rhs)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d src : Nat} {inv : Invocation} {bb : BasicBlock} {f : Callee}
    {abi : Layout} {hook : Hook} {ds : List Nat} {e : End} {finish : Heap → Heap}
    {ps : List Phase} {ops : List Instruction} {p : Phase} {op : Instruction}
def Unwrap (inv : Invocation) (src : Nat) :=
  (inv.func.path = "core::result::impl::expect" ∨
    inv.func.path = "core::result::impl::unwrap") ∧ inv.args.head?.bind Operand.direct = some src

theorem regular_unwrap (h : regular inv = .unwrap src) : Unwrap inv src := by
  unfold regular at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i slot found
  split at h
  · rename_i name
    cases h
    exact ⟨by simpa only [Bool.or_eq_true,beq_iff_eq] using name,found⟩
  · split at h <;> first | contradiction | split at h <;> contradiction

theorem unwrap (h : callee abi hook inv = .unwrap src) : Unwrap inv src := by
  unfold callee at h
  split at h
  · contradiction
  split at h <;> first | exact regular_unwrap h | contradiction | split at h <;> contradiction

inductive Fits (e : End) (finish : Heap → Heap) : List Phase → List Instruction → Prop
  | done : Fits e finish [] []
  | put {p : Phase} {d : Nat} {rhs : Rhs} {ps : List Phase} {ops : List Instruction}
      (tail : Fits e finish ps ops) : Fits e finish (p :: ps) (.put d rhs :: ops)
  | compare {ds : List Nat} {dst : Place} {x y : Operand} {ps : List Phase}
      {ops : List Instruction} {ref : SiteRef} {d : Nat} (tail : Fits e finish ps ops) :
      Fits e finish (⟨ds,.localStep (.assign dst (.binary .ne x y))⟩ :: ps)
        (.invoke ref d .expectFalse none :: ops)
  | call {ds : List Nat} {inv : Invocation} {ref : SiteRef} {d : Nat}
      {how : Poll} {job : Option SiteRef} :
      Fits e finish [⟨ds,.invoke inv⟩] [.invoke ref d how job]
  | inspect {ds : List Nat} {inv : Invocation} {ref : SiteRef} {d : Nat} :
      Fits e finish [⟨ds,.inspect inv⟩,⟨[],.invoke inv⟩] [.visit ref,.put d .any]
  | extract {ds : List Nat} {inv : Invocation} {src d : Nat}
      (kind : Unwrap inv src) :
      Fits e finish [⟨ds,.inspect inv⟩,⟨[],.invoke inv⟩] [.unwrap src,.put d .any]
  | emit {ds : List Nat} {ref : SiteRef} (ret : e = .ret) (idle : finish = id) :
      Fits e finish [⟨ds,.emit⟩] [.visit ref]

theorem tail (ok : Fits e finish (p :: ps) (op :: ops)) : Fits e finish ps ops := by
  cases ok <;> first | assumption | exact .done | exact .put .done

theorem assigned (abi : Layout) (hook : Hook) (last : Bool) (dst : Place) (v : Value)
    (ds : List Nat) (tail : Fits e finish ps ops) :
    Fits e finish (⟨ds,.localStep (.assign dst v)⟩ :: ps)
      ((assignment abi hook last dst v).interpret :: ops) := by
  unfold assignment
  dsimp only
  repeat' first | exact .put tail | exact .compare tail | split

theorem locals (abi : Layout) (hook : Hook) (xs : List Step) (gs : List Group)
    (matched : gs.map Group.instr = xs.filter kept) (tail : Fits e finish ps ops) :
    Fits e finish (gs.map localStep ++ ps) ((statements abi hook xs).map Statement.interpret ++ ops) := by
  induction xs generalizing gs with
  | nil => cases gs <;> first | exact tail | contradiction
  | cons st xs ih =>
    cases st <;> simp only [statements,lower,List.filter_cons,kept,ite_true,
      Bool.false_eq_true,ite_false] at matched ⊢
    all_goals try exact ih gs matched
    all_goals
      cases gs with
      | nil => contradiction
      | cons g gs =>
        cases g with
        | mk ds instr =>
          simp only [List.map_cons,List.cons.injEq] at matched
          rcases matched with ⟨rfl,same⟩
          first | exact .put (ih gs same) | exact assigned _ _ _ _ _ _ (ih gs same)

theorem invoked (kind : callee abi hook inv = f) (ds : List Nat) :
    Fits e finish (invocation ds inv f) (f.interpret (inv.dest.base.getD 0)) := by
  cases f <;> first | exact .put .done | exact .inspect | exact .call | exact .extract (unwrap kind)

theorem last (i : Nat) (bb : BasicBlock) (ds : List Nat) :
    Fits bb.exit (fun mem => flush mem ds (ending i bb ds)) (ending i bb ds)
      (calls (terminator releaseLayout (siteHooks i bb.number) bb.exit)) := by
  unfold ending
  dsimp only
  cases bb.exit with
  | call inv _ _ =>
    exact invoked (abi := releaseLayout) (hook := siteHooks i bb.number) (inv := inv) rfl _
  | ret => cases siteHooks i bb.number <;> first | exact .done | exact .emit rfl rfl
  | _ => exact .done

theorem aligned (i : Nat) (bb : BasicBlock) :
    Fits bb.exit (beforeExit i bb) (phases i bb) (HayateRustUllbcPhases.instructions i bb) :=
  locals _ _ _ _ (HayateRustUllbcSchedule.instructions bb.body) (last i bb _)

theorem offset (ok : Fits e finish ps ops) (k : Nat) :
    Fits e finish (ps.drop k) (ops.drop k) := by
  induction k generalizing ps ops with
  | zero => exact ok
  | succ k ih =>
    cases ps <;> cases ops
    · exact .done
    · cases ok
    · cases ok
    · exact ih (tail ok)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcInteractions
