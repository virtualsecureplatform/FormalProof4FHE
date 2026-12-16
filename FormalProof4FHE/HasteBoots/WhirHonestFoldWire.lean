module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldLink

@[expose] public section
/-! Both main wire receipts and both stage links use one extraction. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldWire
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirTableInput (groups payload)
open WhirRootRegistration (packets source first second)
open WhirLiftTerminal (jobs)
open WhirHonestAdaptiveWire (wire)
open WhirHonestAdaptiveReport (Prepared)
open WhirHonestAdaptiveReceipts (Receipts checks)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirAuxFork (Parent)
open WhirGkrExecution (muTag)
open WhirMainStages (bits)
open WhirGkrCircuit (registered)
open WhirTerminalMachine (design)
open WhirForkExecution (split)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result c.k))
    (w : World) (a : Parent) (p : WhirForkVerifier.Wire c.k) (o : WhirForkVerifier.Output c.k)

def Bound :=
  WhirWireAudit.binding c.l c.z c.d c.reg (groups c.left c.rl hl) (groups c.right c.rr hr)
    c.lc c.rc (payload c.left c.rl hl) (payload c.right c.rr hr) a
    (WhirMerkleCache.cache (step c.k) prog c.budget w)

def Opening :=
  w ∉ WhirFalseOpening.bad c.l c.z c.pow18 c.d c.budget c.fuel (packets c.reg) c.x c.y c.lc c.rc prog

def Ready :=
  let _ := c.nz
  WhirHonestFoldLink.Ready (index := c.index) c.l c.z c.pow18 c.d c.budget c.reg c.ctx
    (groups c.left c.rl hl) (groups c.right c.rr hr) prog w

def Base :=
  let _ := c.nz
  WhirCausalVerifier.Report (index := c.index) c.pow18 c.d c.budget c.fuel c.attempts
    (wire c hl hr).stages c.ctx
    (source (first c.reg) (fun par => groups c.left c.rl hl par.aux))
    (source (second c.reg) (fun par => groups c.right c.rr hr par.aux)) prog w a p o

def Report :=
  let _ := c.nz
  WhirWireAudit.Report (index := c.index) c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.reg c.ctx
    (groups c.left c.rl hl) (groups c.right c.rr hr) prog w a p o

theorem release
    (hit : (history (step c.k) c.budget prog w).1 = .inr (some (a,p,o)))
    (pass : let _ := c.nz
            Prepared c.d c.ctx c.budget prog (wire c hl hr) w a p o)
    (rep : Base c hl hr prog w a p o)
    (safe : Ready c hl hr prog w)
    (unique : WhirUniqueScalar.Unique (step c.k) prog c.budget c.d muTag w)
    (cache : WhirForkCache.Bound c.d c.ctx (step c.k) prog c.budget w)
    (sound : Opening c prog w) (bound : Bound c hl hr prog w a) :
    Report c hl hr prog w a p o ∧
      WhirStageAudit.Pair c.l c.z c.d c.fuel (packets c.reg) a w (history (step c.k) c.budget prog w).2 := by
  let _ := c.nz
  obtain ⟨pair,anchors,check⟩ := WhirHonestAdaptiveReceipts.recover c hl hr
    (p := p) (o := o) (prog := prog) pass
  have held := WhirHonestAdaptiveDelta.held c.d c.ctx c.budget prog c.fuel
    (registered (design (jobs (wire c hl hr).stages))) cache pass.2
  have proof := WhirHonestFoldLink.assemble (index := c.index) c.l c.z c.pow18 c.d c.budget
    c.fuel c.attempts c.reg c.ctx (groups c.left c.rl hl) (groups c.right c.rr hr)
    c.x c.y c.lc c.rc prog w a p o hit rep safe unique held pair anchors sound
  obtain ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,st,resL,resR,ol,orr⟩ := proof
  unfold checks WhirWireAudit.checks at check
  obtain ⟨_,one,two⟩ := split check
  obtain ⟨left,right⟩ := bound
  exact ⟨⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,st,resL,resR,
    ol (WhirMainWire.execution (step c.k) prog w c.lc c.fuel c.d (bits c.pow18) c.x _ _ _
      (payload c.left c.rl hl a) left one),
    orr (WhirMainWire.execution (step c.k) prog w c.rc c.fuel c.d (bits c.pow18) c.y _ _ _
      (payload c.right c.rr hr a) right two)⟩,pair⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldWire
