module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRequiredGroup
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceValues
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupCall

@[expose] public section
/-! Use the observed predicate result and the actual proof projections to execute the extracted witness scan. The local semantics also admit false returns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

open NativeBatch.Engine
open Columns (Methods Public later)


def GroupReturn (c : Call α) :=
  ∃ pf : Vectors.Proof, ∃ flag : Bool,
    c.arg 1 = Values.opening pf ∧ c.out = .flag flag ∧
    Raw.Group.code.normal (Raw.Group.load pf.directory ⟨(c.arg 2).num,(c.arg 3).num⟩ (c.arg 4).num).start =
      some (.flag flag,())

def Scan (m : Model α) := ∀ c, m.primitive groupMethod c → GroupReturn c

variable {n : ℕ} {p : HayateReadRows.Plan n} {f : Span α S} {v : Value α}
    {d : HayateDelayed.Plan} {l : ℕ} {pf : Vectors.Proof}

theorem Group.success (scan : Scan m)
    (ok : Group m v (Values.opening pf) d.early d.keys l) :
    Raw.Group.code.normal (Raw.Group.load pf.directory d l).start = some (.flag true,()) := by
  obtain ⟨c,pass,tag,_,submitted,early,keys,late⟩ := ok
  obtain ⟨q,flag,arg,result,run⟩ := scan c pass
  have eq := Values.opening_injective (arg.symm.trans submitted)
  rw [result] at tag
  have yes : flag = true := by cases flag <;> first | rfl | cases tag
  rw [eq,yes,early,keys,late] at run
  exact run

theorem Span.Valid.group_executed (c : NativeBatch.Engine.Context p) (src : Methods m) (scan : Scan m)
    (cfg : Public b (setup b f.call)) (submitted : f.pcs.arg 5 = Values.opening c.pf)
    (ok : f.Valid m fx b .direct16) :
    Raw.Group.accepts (Columns.plan b) (later b) c := by
  have call := ok.group src cfg
  rw [submitted] at call
  rw [Raw.Group.adapter_iff,← Raw.Group.witness_iff]
  exact Group.success scan call

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
