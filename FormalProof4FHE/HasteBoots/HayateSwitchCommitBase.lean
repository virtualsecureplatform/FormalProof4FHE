module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLanes

@[expose] public section
/-! Execution of Oracle::base up to and including the call of
Oracle::commit. Length multiplication is checked before chunking.
A size mismatch reaches the Rust assertion and has no normal result. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Rows
open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw baseValue)

abbrev MapRows := V → ℕ → ℕ → Store → Option V
abbrev CommitFn := V → Option V

def program (rows : MapRows) (finish : CommitFn) : VM :=
  Code.plain fun id xs =>
    match id,xs with
    | 18,[.vector n _] => some (.word n)
    | 19,[v,k] => some (.pair k v)
    | 21,[it,env] => some (.pair (env.field 0) it)
    | 22,[it] => do
      let .word k := (it.field 1).field 0 | none
      let .vector n g := (it.field 1).field 1 | none
      rows (it.field 0) n k g
    | 23,[v] => finish v
    | _,_ => none

abbrev p := Code.commitBase
def args (a : Setup) (i : Fin 6) (msg : List Raw) :=
  [layer a i,.vector msg.length (original msg)]

def base (fn : CommitFn) (a : Setup) (i : Fin 6) (msg : List Raw) :=
  Code.evaluate (program (lanes a) fn) p 7 (args a i msg)

def start (a : Setup) (i : Fin 6) (msg : List Raw) : Frame :=
  ⟨3,[(1,layer a i),(2,.vector msg.length (original msg))],()⟩

def mapped (v : V) : Frame := ⟨10,[(23,v)],()⟩

variable (rows : MapRows) (fn : CommitFn) (a : Setup) (i : Fin 6) (msg : List Raw)

theorem checked :
    Code.invoke (program rows fn) p 2 (args a i msg) () =
      .atBlock (if decide (msg.length = width i * (stage i).K) then 3 else 4)
        (Code.before (program rows fn) p 1 (args a i msg) ()) := by
  have bound := (fit i).1
  have chk : Code.invoke (program rows fn) p 2 (args a i msg) () =
      .atBlock (if decide (msg.length = width i * (stage i).K % 2^64) then 3 else 4)
        (Code.before (program rows fn) p 1 (args a i msg) ()) := rfl
  rw [Nat.mod_eq_of_lt bound] at chk
  exact chk

theorem mismatch (bad : msg.length ≠ width i * (stage i).K) :
    base fn a i msg = none := by
  unfold base Code.evaluate Code.eval
  rw [show 7 = 2+5 from rfl,Code.invoke_add,checked,decide_eq_false bad]
  rfl

theorem prepared (ok : msg.length = width i * (stage i).K) :
    (start a i msg).has (Code.invoke (program rows fn) p 2 (args a i msg) ()) := by
  rw [checked,decide_eq_true ok]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem mapped_eq {v : V} (ok : rows (layer a i) msg.length (stage i).K (original msg) = some v) :
    Path (program rows fn) p (start a i msg) 3 (mapped v) := by
  intro bank
  let m := (start a i msg).before (program rows fn) p bank 2
  change (mapped v).has (Code.resume 23 10
    ((rows (layer a i) msg.length (stage i).K (original msg)).map (·,m)))
  rw [ok]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem finish_eq (v : V) (b : Store) :
    (match (program rows fn).run p ((mapped v).start b) 2 with
     | .returned x s => some (x,s)
     | _ => none).map Prod.fst = fn v := by
  let m := (mapped v).before (program rows fn) p b 0
  have step : (program rows fn).run p ((mapped v).start b) 1 =
      Code.resume 0 12 ((fn v).map (·,m)) := rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,step]
  cases fn v <;> rfl

theorem base_eq (h : msg.length = width i * (stage i).K) :
    base fn a i msg = fn (.vector (width i)
      (matrix (stage i).N (Honest.columns a i (Rust.source i msg)))) := by
  obtain ⟨b,hb⟩ := Entry.restart (prepared (lanes a) fn a i msg h)
  obtain ⟨g,hg⟩ := Entry.restart (mapped_eq (lanes a) fn a i msg (lanes_eq a i msg h) b)
  unfold base Code.evaluate Code.eval
  rw [show 7 = 2+(3+2) from rfl,Code.invoke_add,hb,Machine.run_add,hg]
  have z := finish_eq (lanes a) fn (.vector (width i)
    (matrix (stage i).N (Honest.columns a i (Rust.source i msg)))) g
  generalize (program (lanes a) fn).run p _ 2 = res at z ⊢
  cases res <;> exact z

end Rows

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
