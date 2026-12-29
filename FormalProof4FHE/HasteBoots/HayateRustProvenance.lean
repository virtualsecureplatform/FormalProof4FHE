module
public import FormalProof4FHE.HasteBoots.HayateRustAssignments

@[expose] public section
/-!
# Check local assignments and branch-dependent joins
-/
namespace FormalProof4FHE.HasteBoots.HayateRustProvenance

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

/-- At a branch on a previous call result, both alternatives are
    tracked until that result can no longer be written. The early mask
    describes that interval. The yes/no masks bound the possible blocks
    reached for each branch. All three masks are checked on the CFG. -/
structure Partition where
  table : File
  split : Split
  early : Nat
  yes : Nat
  no : Nat

def Partition.allow (k : Partition) (pc : Nat) (b : Bool) : Bool :=
  match k.split with
  | .plain => !b
  | _ => (if b then k.yes else k.no).testBit pc

def Partition.unset (k : Partition) (pc : Nat) : Bool :=
  decide (k.split = .count) && k.early.testBit pc

def earlier (k : Partition) (pc : Nat) (ref : SiteRef) :=
  k.unset pc || decide (k.split ≠ .count) || ref.letter != 4

def may (k : Partition) (pc : Nat) (b : Bool) (g : Guard) : Bool :=
  if k.unset pc = false ∧ g.expr = k.split.key ∧ g.tags = [k.split.tag]
  then g.positive == b else true

def site (p : Program) (q : Equations) (k : Partition) (pc : Nat) (b : Bool)
    (r : SiteRef) :=
  earlier k pc r && coherent p q k.table k.split b r

def optional (p : Program) (q : Equations) (k : Partition) (pc : Nat) (b : Bool) :
    Option SiteRef → Bool
  | none => true
  | some r => site p q k pc b r

def call (p : Program) (q : Equations) (k : Partition) (pc : Nat) (b : Bool) :
    Instruction → Bool
  | .visit r => site p q k pc b r
  | .invoke r _ _ w => site p q k pc b r && optional p q k pc b w
  | _ => true

def body (p : Program) (q : Equations) (k : Partition) (bb : Nat) (b : Bool) :
    Nat → List Instruction → Bool
  | _, [] => true
  | n, op :: ops =>
    call p q k (bb+1) b op &&
    assigned (solution k.split b k.table) op (p.write bb n) &&
    body p q k bb b (n+1) ops
def next (k : Partition) (pc dst : Nat) (b : Bool) (gs : List Guard) :=
  (!k.unset dst || k.unset pc) &&
    (!(gs.all (may k pc b)) || k.allow dst b)

def arm (p : Program) (q : Equations) (m : Method) (k : Partition) (bb : Block)
    (b : Bool) (a : Arm) :=
  let gs := checks m bb a.dst
  let pc := bb.number+1
  optional p q k pc b a.marker && gs.all (applies p q k.table k.split b) && next k pc a.dst b gs

def exitOk (p : Program) (q : Equations) (m : Method) (k : Partition) (bb : Block)
    (b : Bool) : Destinations → Bool
  | .stop => true
  | .goto dst => next k (bb.number+1) dst b []
  | .choose arms => arms.all (arm p q m k bb b)

def path (p : Program) (q : Equations) (m : Method) (k : Partition) (b : Bool) :=
  k.allow 1 b && starts p (solution k.split b k.table) &&
    m.blocks.all fun bb =>
      !(k.allow (bb.number+1) b) ||
        (body p q k bb.number b 0 bb.instructions &&
          exitOk p q m k bb b (bb.endOp.exits m.checked))

def valid (p : Program) (q : Equations) (m : Method) (k : Partition) :=
  path p q m k false && (decide (k.split = .plain) || path p q m k true)
end
end FormalProof4FHE.HasteBoots.HayateRustProvenance
