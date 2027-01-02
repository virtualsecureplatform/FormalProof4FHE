module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointLoop

@[expose] public section
/-! Derive the taken matrix-point loop edge from Rust's unsigned comparison and both live word bounds. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
def runLocals (i j : Nat) (mem : Heap) :=
  (source i j).bind fun b => localSteps b.body mem

def runExit (lib : Imports S) (i j : Nat) (mem : Heap) :=
  (source i j).bind fun b => HayateRustUllbcExit.leave lib.cleanup false mem b.exit

theorem Resumes.local_exit {check : Heap → Prop} (ran : Resumes lib i post y (some j) mem x)
    (no : (source i j).any (fun b => quiet b.exit) = true)
    (begin₀ : ∃ m, runLocals i j mem = some m ∧ check m)
    (finish : ∀ m, check m → ∃ m', runExit lib i j m = some (pc,m') ∧ test m') :
    ∃ m, test m ∧ Resumes lib i post y pc m x := by
  obtain ⟨fuel,depth,_,run⟩ := ran
  cases run with
  | cons valid rest =>
    obtain ⟨m,eq,h⟩ := begin₀
    simp only [runLocals,valid.hit,Option.bind_some,valid.localRun,Option.some.injEq] at eq
    subst m
    simp only [valid.hit,Option.any_some] at no
    have move := valid.called
    have same : ∀ {h : Handler S} {k j : Nat} {s t : S} {m a : Heap} {ev : Option Receipt}
        {op : HayateRustUllbc.End}, Observed h k j s m op a t ev → quiet op = true → t = s := by
      intro _ _ _ _ _ _ _ _ _ call local₀
      cases call <;> first | rfl | contradiction
    obtain ⟨_,done,checked⟩ := finish _ h
    rw [←Loop.quiet_frame move no] at done
    simp only [runExit,valid.hit,Option.bind_some,valid.leaves,Option.some.injEq,Prod.mk.injEq] at done
    rw [done.1,done.2,same move no] at rest
    exact ⟨_,checked,_,_,_,rest⟩

theorem PointLoop.compare (args : PointLoop mem tr ptr label num width idx vals)
    (ran : Resumes machine 51 post stop (some 3) mem start)
    (le : idx ≤ num) (bound : num < 2^64) :
    ∃ m, PointLoop m tr ptr label num width idx vals ∧
      Resumes machine 51 post stop (some (if idx < num then 4 else 5)) m start := by
  apply ran.local_exit (check := fun m => SavedSlots pointSlots mem m ∧
    m (.localSlot 8) = .bits (Visitor.ltWord idx num)) rfl
  · rw [←overwrite args.index,←overwrite args.bound]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨kept,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt bound),
    Nat.mod_eq_of_lt bound] at bit
  suffices ∃ m', runExit machine 51 3 m =
      some (some (if idx < num then 4 else 5),m') ∧ SavedSlots pointSlots m m' by
    obtain ⟨m',hit,kept'⟩ := this
    exact ⟨_,hit,args.kept (kept.trans kept')⟩
  rw [←overwrite bit]
  by_cases lt : idx < num
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
