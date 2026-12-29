module
public import FormalProof4FHE.HasteBoots.HayateSingle

@[expose] public section
/-!
# Ordered PQ128 requests for the native verifier

The field count is in base coefficients. The byte count is in
bytes. Child seeds, finishes and the zero-length type declarations
appear in the exported sequence but consume no algebraic slot.
The plan describes the path up to any first exceptional draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateDrawPlan

open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateNative (Batch)
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

inductive Kind where
  | prime (count : ℕ)
  | extension
  | cosets (draws : ℕ)
  deriving Repr, DecidableEq

structure Draw where
  label : String
  kind : Kind
  heavy : Bool
  deriving Repr, DecidableEq

def base (name : String) (count : ℕ) (heavy : Bool := false) : Draw :=
  ⟨name,.prime count,heavy⟩

def scalar (name : String) (heavy : Bool := false) : Draw := ⟨name,.extension,heavy⟩

def index (t : ℕ) : Draw := ⟨"WHIR coset queries v1",.cosets t,true⟩

def copies (ds : List Draw) : ℕ → List Draw
  | 0 => []
  | n+1 => ds ++ copies ds n

def packed (n : ℕ) : List Draw :=
  base "packed zero atomic equality v4" (8*n) ::
  base "packed zero atomic first coins v4" (8*9) ::
  List.replicate n (base "packed independent challenges" 8)

def shared (label : String) (n : ℕ) (batch : Bool) : List Draw :=
  if batch then base label 6 true :: copies (packed n) 6 else packed n

def mu := scalar "Mult-GKR layer fold mu"

def tree : ℕ → List Draw
  | 0 => [mu]
  | n+1 => tree n ++ ([scalar "Mult-GKR layer batch alpha"] ++
      (List.replicate (n+1) (scalar "Mult-GKR sumcheck rho") ++ [mu]))

def lookup (jobs depth : ℕ) : List Draw :=
  copies [scalar "extension tuple hash challenge",scalar "extension tuple reciprocal challenge"]
    jobs ++ tree depth

def batchFold (rho : String) (n : ℕ) :=
  scalar "WHIR deferred batch gamma v1" true :: scalar rho ::
  List.replicate n (scalar "LiftWHIR sparse BatchFold variable v1")

def alphas (n : ℕ) := List.replicate n (scalar "WHIR sumcheck alpha v1")

def round (k t : ℕ) (rest : List Draw) :=
  alphas k ++ scalar "WHIR ood point v1" :: index t :: scalar "WHIR shift gamma v1" :: rest

def last (k t : ℕ) := alphas k ++ [index t]

structure Queries where
  first : ℕ
  third : ℕ
  fourth : ℕ
  deriving Repr, DecidableEq

def queries : Protocol16BlowupProfile → Queries
  | .b2_unitCol => ⟨576,212,127⟩
  | .b4_unitCol => ⟨254,140,94⟩
  | .b8_unitCol => ⟨168,111,80⟩

def lifted (r : ℕ) (q : Queries) :=
  batchFold "LiftWHIR sparse BatchFold row v1" 18 ++
    scalar "LiftWHIR batch DEEP alpha" :: scalar "LiftWHIR batch DEEP alpha round 2" ::
      ((List.replicate r (scalar "LiftWHIR multi-root row fold r") ++
      [scalar "LiftWHIR DEEP batch gamma",scalar "LiftWHIR DEEP batch gamma round 2"]) ++
      round 0 q.first (round 4 q.first (round 4 q.third (last 4 q.fourth))))

def plain (q : Queries) :=
  batchFold "WHIR plain sparse BatchFold table v1" 11 ++
    scalar "WHIR shared multi-root eta v1" true ::
      round 0 q.first (round 3 q.first (last 2 q.third))

def fused (k : ℕ) :=
  copies (List.replicate 18 (base "accumulator independent lane challenges" 8) ++ packed 17) k

def prefixed (e : ℕ) :=
  packed (17+e) ++ (List.replicate 7 (base "HasteBoots v17 final_acc poly q" 8) ++
    [base "HasteBoots v17 final_acc half q" 8])

structure Plan where
  early : List Draw
  gkr : List Draw
  late : List Draw
  pcs : List Draw

def Plan.effective (p : Plan) := p.early ++ (p.gkr ++ (p.late ++ p.pcs))

def main (pre : Bool) (k e r : ℕ) (q : Queries) : Plan :=
  ⟨shared "HasteBoots Role-0 shared-key fold taus v16" 17 (decide (1 < k)),
    lookup 18 (20+e),if pre then prefixed e else fused k,lifted r q⟩

def key (k e : ℕ) (q : Queries) : Plan :=
  ⟨copies (List.replicate 8 (base "canonical key-switch virtual input challenges v16" 8)) k ++
      shared "HasteBoots shared-key fold taus v16" 7 (decide (1 < k)),
    lookup 13 (10+e),copies (packed 7) k,plain q⟩

inductive Entry where
  | draw (d : Draw)
  | seed
  | identity
  | finish
  deriving Repr, DecidableEq

def child (ds : List Draw) : List Entry :=
  .seed :: .identity :: (ds.map Entry.draw ++ [.finish])

def Plan.entries (p : Plan) :=
  p.early.map Entry.draw ++ (child p.gkr ++ (p.late.map Entry.draw ++ child p.pcs))

def Entry.effective : Entry → Option Draw
  | .draw d => some d
  | _ => none

def Entry.wire : Entry → ℕ × ℕ × String
  | .draw ⟨label,.prime n,_⟩ => (1,n,label)
  | .draw ⟨label,.extension,_⟩ => (6,6,label)
  | .draw ⟨label,.cosets n,_⟩ => (0,n*8,label)
  | .seed => (0,64,"classical child seed")
  | .identity => (6,0,"typed extension identity")
  | .finish => (0,64,"classical child finish")

def Entry.line (e : Entry) :=
  let (d,n,label) := e.wire
  s!"{d} {n} {label}"

def rows (pre : Bool) (k : ℕ) := (if pre then 60 else 66) * k + 96

def requests (pre : Bool) (k : ℕ) (prof : Protocol16BlowupProfile) :=
  let e := Nat.clog 2 k
  let q := queries prof
  (main pre k e (rows pre k) q).entries ++ (key k e q).entries

end FormalProof4FHE.HasteBoots.HayateDrawPlan
