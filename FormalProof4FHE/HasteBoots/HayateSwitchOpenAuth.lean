module
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenObserved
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


def checkOpening (api : Backend) (op : Sparse) (r : Digest) (depth : ℕ)
    (ids : List ℕ) (w : ℕ) (s : Cursor) : Slot a × Cursor :=
  match api.authenticate w r depth ids op.symbols op.siblings with
  | none => (.flag false,s)
  | some keys => (.flag true,s.record keys)

def openingMachine (api : Backend) : Machine (Atom a) Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 22,[.word u] => some (.word u.log2,m)
    | 97,[.custom (.opening op),.custom (.digest r),.word depth,.custom (.index _j ids),.word w] =>
      let ans := checkOpening (a := a) api op r depth (Wire.positions ids) w m.state
      some (ans.1,{m with state := ans.2})
    | _,_ => none⟩

def authenticate (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) : Read a :=
  Code.eval (openingMachine api) Code.authenticate 5
    [.custom (.opening op),(stageAt a j).cell,digest r,.custom (.index j ids),.flag base] s

theorem auth_eq (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) :
    authenticate api a j op r ids base s = some (Model.auth api a j op r ids base s) := by
  have step : authenticate api a j op r ids base s =
      some (checkOpening api op r (P a j).n.log2 (Wire.positions ids)
        ((2^(P a j).d * (if base then 1 else 6)) % 2^64) s) := by
    cases base <;> rfl
  rw [step,← fmt_width,Nat.mod_eq_of_lt (format_size a j base).2.1]
  rfl
end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
