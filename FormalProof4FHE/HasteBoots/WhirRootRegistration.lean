module
public import FormalProof4FHE.HasteBoots.WhirRawAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRootRegistration
open WhirStageReader (Spec Message Package stages planAt)
open WhirMainStages (opening bits Machine)
open WhirMainInner (Inner)
noncomputable section
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageWire (place publicLayout rowFrame masked unmasked)
open WhirSharedMachine (history)
open WhirGkrBooks (Located schema)
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
open WhirJointBatch (Measured main)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
open WhirLiftCache (words)
open WhirMerkleCache (cache)
open WhirDeltaParent (child)
open WhirOtp (Memory)
open WhirCacheAgreement (Commitments)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)

open WhirStageReader (lift read Branch Recovered pre)
open WhirStageAcceptance (Pads)
variable {s : Setup} {n m g r q index : ℕ}
    {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {pr : Digest} {u : World} {comm : Commitments}
    {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {cfg : Spec data.shape.extra r} {b : Branch c data cfg}
    {a aux : Memory} {fuel : ℕ}

open WhirLiftCache (Groups)
open WhirGkrBooks (Schema)
open WhirJointSource (Layout)
open WhirDeltaParent (Parent)

/-- The registration is fixed by the auxiliary root. Payloads may
still depend on the entire outer parent. -/
structure Entry (s : Setup) (r : ℕ) where
  desc : Schema s
  layout : Layout s r 18

def entry (b : Branch c data cfg) : Entry s r :=
  ⟨schema data,publicLayout (cfg.book.parts cfg.j) b.reg⟩

variable (book : Digest → Entry s r) (groups : Parent → Groups g r)

def source : Source s g r 18 228 19 1 :=
  ⟨main,fun p => (book p.aux).desc,fun p => (book p.aux).layout,groups⟩

def Resolved (b : Branch c data cfg) (groups : Parent → Groups g r)
    (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (q index : ℕ) (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    ((child pr par u).input <+: msg.head ++ rowFrame cfg.shape msg.values →
    Pads d a → d.word = words (groups par) 19 1 (cache step start q u) →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)

theorem resolve (matchRoot : book (comm.roots 0) = entry b)
    (draws : WhirStageAudit.Draws pr fuel cfg b.payload u (history step q start u).2)
    (h : Recovered b (source book groups) pr step start q index u comm a aux)
    (inner : Inner (opening cfg b.payload pr)) :
    Resolved b groups pr step start q index u comm a aux := by
  obtain ⟨par,fst,last,loc,ok⟩ := WhirStageAudit.recover draws h
  rw [loc.2.1] at matchRoot
  exact ⟨par,fst,last,loc,fun pref pads word =>
    ok (congrArg Entry.desc matchRoot) (congrArg Entry.layout matchRoot) pref pads word inner⟩

end
noncomputable section
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup)
open NativeRootMessage (Digest)
open WhirStageReader (resize)
variable {br ks : Setup} {n m k pl pk gl gr rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

def root (a : Parent) := a.fields.2.2.2.1

structure Registry (l : Spec pl rl) (z : Spec pk rr) (br ks : Setup) (n m k : ℕ) where
  template : Digest → Package l z br ks n m k
  left : (a : Parent) → Message (resize l (template (root a)).leftWidth)
  right : (a : Parent) → Message (resize z (template (root a)).rightWidth)

variable (reg : Registry l z br ks n m k)

def packets (a : Parent) : Package l z br ks n m k :=
  let p := reg.template (root a)
  {p with
    left := {p.left with payload := reg.left a}
    right := {p.right with payload := reg.right a}}

def first (d : Digest) := entry (reg.template d).left
def second (d : Digest) := entry (reg.template d).right

theorem installed (ctx : Digest) (a : Parent) :
    first reg ((WhirForkCache.commits ctx a).roots 0) = entry (packets reg a).left ∧
    second reg ((WhirForkCache.commits ctx a).roots 0) = entry (packets reg a).right :=
  ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirRootRegistration
