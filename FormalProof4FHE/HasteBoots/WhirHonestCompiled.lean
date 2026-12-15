module
public import FormalProof4FHE.HasteBoots.WhirHonestPrefix

@[expose] public section
/-! The generated verifier output itself satisfies the compiled PBS
statement. No replacement of its gate batch is required. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompiled
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirForkVerifier (Wire Output verify stage)
open WhirHonestStatement (Lookups plan fill)
open WhirHonestLoop (Run)
open WhirHonestFork (generate Honest)
open WhirPbsAssignment (Assignment request pads)
open WhirPbsCase (build)
open WhirPbsTransfer (Separate original)
open WhirPbsRelation (result circuit)
open WhirMultiplicity (publicData)
noncomputable section

def spec (c : Case) (p : Parent) := WhirGkrCircuit.spec (plan c p)

variable (c : Case) (p : Parent) (a b d : Memory) (seed : Wire c.k)

theorem unchanged (f : Wire c.k) (o : Output c.k)
    (h : let _ := c.nz
         Honest (spec c) p a b d seed f o) :
    fill c p a o o.batch.rs o.batch.rho o.batch.zs = o := by
  let _ := c.nz
  obtain ⟨_,eq,_⟩ := h
  unfold fill
  change o.batch = WhirHonestBatch.batch (circuit c p) a o.lin o.batch.rs o.batch.rho o.batch.zs at eq
  rw [← eq]

def Ready (w : World) :=
  let _ := c.nz
  WhirHonestPrefix.Ready w c.d c.ctx (spec c) p a b d seed c.fuel

def Executed (w : World) (f : Wire c.k) (o : Output c.k) (log : List Observation) :=
  let _ := c.nz
  let pub := publicData c.ctx (spec c)
  let data := stage pub p f o.batch o.lin o.fold
  Run w (generate c.d c.ctx (spec c) p a b d seed c.fuel) (f,o) log ∧
  Run w (verify c.d pub p f c.fuel) o log ∧
  WhirAuxBatch.Opened (WhirEtaBase.matrix 15 (WhirHonestMatrix.base (circuit c p) a b d)
    data.weights data.sent) o.beta ∧ WhirStatement.holds c p o

theorem execute (w : World) (ready : Ready c p a b d seed w)
    (valid : WhirRadixRows.Valid (circuit c p) a (WhirPbsWord.memory (circuit c p) a))
    (lookup : Lookups c p a b d) :
    ∃ f o log, Executed c p a b d seed w f o log := by
  let _ := c.nz
  obtain ⟨f,o,log,h1,h2,h3⟩ :=
    WhirHonestPrefix.verified w c.d c.ctx (spec c) p a b d seed c.fuel ready
  have st := WhirHonestStatement.statement c p a b d valid lookup o
    o.batch.rs o.batch.rho o.batch.zs
  rw [unchanged c p a b d seed f o h3] at st
  exact ⟨f,o,log,h1,h2,WhirHonestFork.opened c.ctx (spec c) p a b d seed h3 valid
    lookup.1 lookup.2.1,st⟩

theorem compiled (v : Assignment) (parent : Parent) (br ks : Memory) (s : Wire v.base.k)
    (w : World) (ready : Ready (build (request v)) parent (pads v parent) br ks s w)
    (sep : Separate v parent) {g : Memory}
    (base : WhirRadixRows.Valid (original v parent) (pads v parent) g)
    (right : v.claim.output = result v.claim)
    (lookup : Lookups (build (request v)) parent (pads v parent) br ks) :
    ∃ f o log, Executed (build (request v)) parent (pads v parent) br ks s w f o log :=
  execute _ _ _ _ _ _ w ready ((WhirPbsTransfer.compiled v parent sep base).mpr right) lookup

end
end FormalProof4FHE.HasteBoots.WhirHonestCompiled
