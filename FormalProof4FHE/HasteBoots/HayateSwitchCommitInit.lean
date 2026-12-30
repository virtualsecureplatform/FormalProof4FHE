module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitSize

@[expose] public section
/-! Initialize the flat vector, copy the complete leaf slice into its
prefix and read the root through the checked final index. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 170000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

def storeSlice (m : Locals Data Unit) (k start len : ℕ) (v : V) : Option (V × Locals Data Unit) := do
  let .vector n f := m.slots k | none
  let .vector l g := v | none
  if start + len ≤ n ∧ l = len then
    pure (.empty,m.write k (.vector n (copy f start len g)))
  else none

def initCalls : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 120,[x,.word n] => some (.vector n (fun _ => x),m)
  | 305,[.vector n _] => some (.word n,m)
  | 658,[.ptr k,r] => do
    let .word l := r.field 0 | none
    let .vector n _ := m.slots k | none
    if l ≤ n then pure (.custom (.slice k 0 l),m) else none
  | 503,[.custom (.slice k start len),v] => storeSlice m k start len v
  | _,_ => none

def initVM : VM := ⟨globals,initCalls⟩
def init (leaves z : V) (s : ℕ) :=
  Code.evaluate initVM Code.treeInit 5 [leaves,z,.word s]

def initial (n : ℕ) (f : Store) (z : V) := copy (fun _ => z) 0 n f

theorem init_eq (n s : ℕ) (f : Store) (z : V) (h : n ≤ s) :
    init (.vector n f) z s = some (.vector s (initial n f z)) := by
  let xs : List V := [.vector n f,z,.word s]
  let m := Code.before initVM Code.treeInit 2 xs ()
  have step : Code.invoke initVM Code.treeInit 3 xs () =
      Code.resume 9 7 (if n ≤ s then some (.custom (.slice 4 0 n),m) else none) := rfl
  rw [ite_eq_left h] at step
  let b := (Entry.mk 7 [] ()).before initVM Code.treeInit
    (m.write 9 (.custom (.slice 4 0 n))).slots 0
  have put : Code.invoke initVM Code.treeInit 4 xs () =
      Code.resume 7 8 (if 0+n ≤ s ∧ n = n then
        some (.empty,b.write 4 (.vector s (initial n f z))) else none) := by
    rw [Code.invoke_add _ _ 3 1,step]
    rfl
  rw [ite_eq_left (by omega)] at put
  change Code.evaluate initVM Code.treeInit 5 xs = _
  rw [Code.evaluate,Code.eval,Code.invoke_add _ _ 4 1,put]
  rfl

theorem initial_eq {n i : ℕ} (f : Store) (z : V) (h : i < n) :
    initial n f z i = f i := by simp [initial,copy,h]

def lastSlot (t : V) (s : ℕ) := Code.evaluate initVM Code.treeRoot 2 [t,.word s]

def reading (s : ℕ) (f : Store) (idx : ℕ) : Frame :=
  ⟨2,[(1,.vector s f),(4,.word idx)],()⟩

theorem readLast (s idx : ℕ) (f : Store) (lt : idx < s) (d : Digest)
    (hd : f idx = digest d) (b : Store) :
    initVM.run Code.treeRoot ((reading s f idx).start b) 1 = .returned (digest d) () := by
  let bank := Bank.put (writeAll b (reading s f idx).live) 3
    (if idx < s then f idx else .empty)
  change Progress.returned ((if idx < s then f idx else .empty).deref bank) () = _
  rw [ite_eq_left lt,hd]
  rfl

theorem checkedIndex (s : ℕ) (f : Store) (lt : sub s 1 < s) :
    (reading s f (sub s 1)).has
      (Code.invoke initVM Code.treeRoot 1 [.vector s f,.word s] ()) := by
  let m := Code.before initVM Code.treeRoot 0 [.vector s f,.word s] ()
  have step : Code.invoke initVM Code.treeRoot 1 [.vector s f,.word s] () =
      (if decide (sub s 1 < s) = true then .atBlock 2 m else .stopped) := rfl
  rw [ite_eq_left (decide_eq_true lt)] at step
  rewrite [step]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem fetched (s idx : ℕ) (f : Store) (lt : idx < s) (d : Digest)
    (hd : f idx = digest d) {xs : List V}
    (got : (reading s f idx).has (Code.invoke initVM Code.treeRoot 1 xs ())) :
    Code.evaluate initVM Code.treeRoot 2 xs = some (digest d) := by
  obtain ⟨b,h⟩ := Entry.restart got
  rw [Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h,readLast _ _ _ lt d hd]
  rfl

theorem lastSlot_eq (s : ℕ) (f : Store) (lo : 0 < s) (hi : s < 2^64)
    (d : Digest) (hd : f (s-1) = digest d) :
    lastSlot (.vector s f) s = some (digest d) := by
  have h : sub s 1 < s := by rw [sub_eq lo hi]; omega
  have got := checkedIndex s f h
  rw [sub_eq lo hi] at got h
  exact fetched _ _ _ h d hd got

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
