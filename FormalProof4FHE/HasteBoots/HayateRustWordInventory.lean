module
public import FormalProof4FHE.HasteBoots.HayateRustWordAgreement
public import FormalProof4FHE.HasteBoots.HayateRustSource.Returns

@[expose] public section
/-!
# Scalar input counts before and after dropping dead writes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordInventory

open HayateRustSource HayateRustMir
open HayateRustLiveWords (live)
open HayateRustWordSites (expression)
open HayateRustTagReads (before)
open HayateRustWordFlow (extra exit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {op : Instruction}
    {ops : List Instruction} {ds : List Nat}
def driver (i j : Nat) : Bool :=
  (if visitsWhirRounds i then j == 22 else
    (i == knownLoop.id || i == extractLoop.id || i == rotationLoop.id ||
      i == slotDigests.id || i == drawRows.id) &&
      j == (if i == slotDigests.id then 7 else 3)) ||
  (i == helper92.id || i == helper105.id) && (j == 0 || j == 1) ||
  (i == helper39.id || i == helper54.id) && j == 0

def storage (bb : Block) (k : Nat) :=
  match bb.statements[k]? with
  | some (.live _) => true
  | _ => false

def supplied (i : Nat) (bb : Block) (k : Nat) : Bool :=
  driver i bb.number || storage bb k || (expression i bb.number k).isSome ||
    match (producers i).write bb.number k with
    | some (.compare _ _) => true
    | _ => false

def request (i : Nat) (bb : Block) (k : Nat) : Instruction → Option Nat
  | .put d .any => if supplied i bb k then none else some d
  | _ => none
/-- Record each raw scalar request in instruction order and whether
    the destination is live immediately after that instruction. -/
def scan (i : Nat) (bb : Block) : Nat → List Instruction → List Nat × List (Nat × Bool)
  | _,[] => (exit i bb.number bb.endOp,[])
  | k,op :: ops =>
    let (ds,rows) := scan i bb (k+1) ops
    let points := match request i bb k op with
      | none => rows
      | some d => (k,ds.contains d) :: rows
    (extra i bb.number k ++ before (tags i) op ds,points)

def rows (i : Nat) (bb : Block) := (scan i bb 0 bb.instructions).2

def measure (i : Nat) :=
  (methods i).blocks.foldl (fun (counts : Nat × Nat) bb =>
    let line := rows i bb
    (counts.1 + line.length,counts.2 + line.countP Prod.snd)) (0,0)

def totals :=
  (List.range count).foldl (fun (counts : Nat × Nat) i =>
    let x := measure i
    (counts.1 + x.1, counts.2 + x.2)) (0,0)
set_option maxHeartbeats 510000000 in
set_option maxRecDepth 140000 in
theorem verified : totals = (14111,966) := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustWordInventory
