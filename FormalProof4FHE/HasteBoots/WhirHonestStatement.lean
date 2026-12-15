module
public import FormalProof4FHE.HasteBoots.WhirHonestBatch

@[expose] public section
/-! Construct the gate and terminal part of the public statement, keeping
the two lookup measurements separate from verifier acceptance. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStatement
open WhirGoldFour (K)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirForkVerifier (Output)
open WhirOtp (Memory)
open WhirGateCubic (Vec)
open WhirRootRegistration (packets)
open WhirGateBalance (balanced)
open WhirPbsWord (memory)
open WhirPbsRelation (circuit result)
open WhirPbsAssignment (Assignment pads request)
open WhirPbsTransfer (original Separate)
open WhirDeltaGroups (Separated)
open WhirStatement (measured holds)
noncomputable section

variable (c : Case) (p : Parent) (a b d : Memory)

def plan :=
  let _ := c.nz
  let st := WhirStageReader.stages c.l c.z (packets c.reg)
  WhirTerminalMachine.design (WhirLiftTerminal.jobs st) p

def Lookups :=
  let pkg := packets c.reg p
  let l := WhirGkrCircuit.spec (plan c p)
  Separated l.br 1 a b ∧ Separated l.ks 2 a d ∧
    measured pkg.left c.d a b ∧ measured pkg.right c.d a d

def fill (o : Output c.k) (r : Vec c.k) (rho : K) (z : Vec c.k) : Output c.k :=
  { o with batch := WhirHonestBatch.batch (circuit c p) a o.lin r rho z }

theorem statement (h : WhirRadixRows.Valid (circuit c p) a (memory (circuit c p) a))
    (lookup : Lookups c p a b d) (o : Output c.k) (r : Vec c.k) (rho : K) (z : Vec c.k) :
    holds c p (fill c p a o r rho z) := by
  let _ := c.nz
  obtain ⟨br,ks,left,right⟩ := lookup
  have ok := WhirGateBalance.valid _ _ h
  exact ⟨![a,b,d,balanced (circuit c p) a],WhirHonestBatch.consistent _ _ _ _ _ _,
    ok.1,ok.2,WhirGkrCircuit.verified (plan c p) _ _ _ _ ok.2 ok.1 br ks,left,right⟩

theorem compiled (v : Assignment) (parent : Parent) (br ks : Memory)
    (sep : Separate v parent) {g : Memory}
    (base : WhirRadixRows.Valid (original v parent) (pads v parent) g)
    (right : v.claim.output = result v.claim)
    (lookup : Lookups (WhirPbsCase.build (request v)) parent (pads v parent) br ks)
    (o : Output v.base.k) (r : Vec v.base.k) (rho : K) (z : Vec v.base.k) :
    let c := WhirPbsCase.build (request v)
    holds c parent (fill c parent (pads v parent) o r rho z) :=
  statement _ _ _ _ _ ((WhirPbsTransfer.compiled v parent sep base).mpr right)
    lookup o r rho z

end
end FormalProof4FHE.HasteBoots.WhirHonestStatement
