module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseSchedule
public import FormalProof4FHE.HasteBoots.HayateSwitchHashLeaves
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRead

@[expose] public section
/-! Execute the opening wrapper in both formats. The callee receives
the column depth and the width in raw words. Its successful record is
passed on unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


theorem eight_width (a : Setup) (j : Fin 6) (base : Bool) :
    8 * (Model.format a j base).width < 2^64 := by
  have fits : ∀ i : Fin 6, ∀ b : Bool, 8 * (2^(depth i) * (if b then 1 else 6)) < 2^64 :=
    by decide +kernel
  rw [fmt_width]
  exact fits j base

theorem sparse_iff (api : Backend) (op : Sparse) (r : Digest) (ids : (P a j).Draws)
    (base : Bool) (t : List InputIndexedOracle.Input) :
    let q := sparseRequest op r (P a j).n.log2 (Wire.positions ids) (Model.format a j base).width
    (Merkle.vm (Hashing.calls api)).reaches Code.sparse (.atBlock 0 (Code.args q.args []))
        (.flag true) t ↔
      (Model.format a j base).authenticate api (Serialize.normalize op) r ids = some t := by
  have ok := schedule_shape op r ids base
  exact Merkle.accepts_iff ok (fn := Hashing.calls api) (api := api) (fun us _ => Hashing.groups_eq api us)
    (fun size => Hashing.leaves_eq api _ _ ok.pos (eight_width a j base) ok.sorted size) t

def checkOpening (api : Backend) (op : Sparse) (r : Digest) (depth : ℕ)
    (ids : List ℕ) (w : ℕ) (s : Cursor) : Read a := do
  let trace ← Merkle.verify (Hashing.calls api) (sparseRequest op r depth ids w)
  return match trace with
  | none => (.flag false,s)
  | some keys => (.flag true,s.record keys)

def openingMachine (api : Backend) : Machine (Atom a) Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 22,[.word u] => some (.word u.log2,m)
    | 97,[.custom (.opening op),.custom (.digest r),.word depth,.custom (.index _j ids),.word w] =>
      (checkOpening (a := a) api op r depth (Wire.positions ids) w m.state).map
        fun ans => (ans.1,{m with state := ans.2})
    | _,_ => none⟩

def authenticate (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) : Read a :=
  Code.eval (openingMachine api) Code.authenticate 5
    [.custom (.opening op),(stageAt a j).cell,digest r,.custom (.index j ids),.flag base] s

theorem auth_eq (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) :
    authenticate api a j op r ids base s = some (Model.auth api a j op r ids base s) := by
  have step : authenticate api a j op r ids base s =
      checkOpening api op r (P a j).n.log2 (Wire.positions ids)
        ((2^(P a j).d * (if base then 1 else 6)) % 2^64) s := by
    let args : List (Slot a) :=
      [.custom (.opening op),(stageAt a j).cell,digest r,.custom (.index j ids),.flag base]
    let m := Code.before (openingMachine api) Code.authenticate 3 args s
    let reply := checkOpening (a := a) api op r (P a j).n.log2 (Wire.positions ids)
      ((2^(P a j).d * (if base then 1 else 6)) % 2^64) s
    have call : Code.invoke (openingMachine api) Code.authenticate 4 args s =
        Code.resume 0 7 (reply.map fun ans => (ans.1,{m with state := ans.2})) := by
      cases base <;> rfl
    change Code.eval (openingMachine api) Code.authenticate (4+1) args s = reply
    unfold Code.eval
    rw [Code.invoke_add,call]
    cases reply <;> rfl
  rw [step,← fmt_width,Nat.mod_eq_of_lt (format_size a j base).2.1]
  rw [checkOpening,Hashing.verify_eq api (schedule_shape op r ids base) (eight_width a j base)]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
