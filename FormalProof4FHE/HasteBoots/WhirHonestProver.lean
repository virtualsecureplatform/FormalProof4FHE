module
public import FormalProof4FHE.HasteBoots.WhirHonestMasked

@[expose] public section
/-! Compose the compiled PBS prefix and the generated auxiliary proof.
Only the group descriptors and representative flags come from the seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProver
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirAuxFork (Parent)
open WhirLogSelection (Case)
open WhirForkVerifier (Wire Output stage)
open WhirHonestCompiled (spec unchanged)
open WhirMultiplicity (publicData)
open WhirOodBinding (Auxiliary)
open WhirHonestChain (Nonces)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)
open WhirGroundQueries (answer)
open WhirGroupSlots (fill empty)
open WhirHonestInstall (setup Accepted)
open WhirProofLoop (Proof)
open WhirContinuation (Trace)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (w : World)
    (c : Case) (parent : Parent) (a b d : Memory) (seed : Wire c.k)
    (v : ℕ → K) (ns : Nonces)

def rows := WhirHonestMatrix.base (circuit c parent) a b d

def Committed :=
  WhirHonestBase.Committed w c.ctx ((fill seed.groups empty (List.ofFn id)).getD empty)
    (WhirHonestSource.blocks aux.first.w (rows c parent a b d) aux.first.half) seed.groups

def throughEta :=
  let _ := c.nz
  WhirHonestMasked.generate c.d c.ctx (spec c) parent a b d seed c.fuel w aux.first.w v

def start (f : Wire c.k) (o : Output c.k) :=
  let _ := c.nz
  setup (publicData c.ctx (spec c)) parent f o c.fuel (rows c parent a b d) v

def generate : Option (Wire c.k × Output c.k × Trace) :=
  (answer (throughEta aux w c parent a b d seed v) w).bind fun fo =>
  (WhirHonestChain.build aux w (start c parent a b d v fo.1 fo.2) ns).bind fun pt =>
    some ({ fo.1 with proof := pt.1 },fo.2,pt.2)

theorem accepted (bound : Committed aux w c parent a b d seed)
    (valid : WhirRadixRows.Valid (circuit c parent) a (WhirPbsWord.memory (circuit c parent) a))
    (lookup : Lookups c parent a b d)
    (f : Wire c.k) (o : Output c.k) (tr : Trace)
    (gen : generate aux w c parent a b d seed v ns = some (f,o,tr)) :
    let _ := c.nz
    WhirStatement.holds c parent o ∧
    Accepted c.d (publicData c.ctx (spec c)) parent f o c.fuel w
      (WhirLifetimeSearch.path (throughEta aux w c parent a b d seed v) w) aux f.proof tr := by
  let _ := c.nz
  simp only [generate,Option.bind_eq_some_iff,Option.some.injEq] at gen
  obtain ⟨⟨base,out⟩,hp,⟨p,t⟩,hg,eq⟩ := gen
  have pair := Prod.mk.inj eq
  obtain ⟨ho,ht⟩ := Prod.mk.inj pair.2
  have hf := pair.1
  subst f o tr
  have hpRun := WhirHonestPrefix.trace w _ _ hp
  obtain ⟨run,slots,groups,mask,root⟩ := WhirHonestMasked.replay c.d c.ctx (spec c)
    parent a b d seed c.fuel w aux.first.w v hpRun
  let pub := publicData c.ctx (spec c)
  let fixed := WhirHonestMasked.update c.ctx seed w aux.first.w v
    (stage pub parent base out.batch out.lin out.fold) out.beta
  obtain ⟨verified,honest⟩ := WhirHonestFork.replay c.d c.ctx (spec c) parent a b d fixed c.fuel run
  have opened := WhirHonestFork.opened c.ctx (spec c) parent a b d fixed honest valid
    lookup.1 lookup.2.1
  have st := WhirHonestStatement.statement c parent a b d valid lookup out
    out.batch.rs out.batch.rho out.batch.zs
  rw [unchanged c parent a b d fixed base out honest] at st
  have matched : WhirHonestInstall.Matches pub parent base out w aux (rows c parent a b d) v := by
    refine ⟨mask,?_,root⟩
    rw [groups]
    unfold Committed at bound
    rw [slots.1] at bound
    exact bound
  exact ⟨st,WhirHonestInstall.installed c.d pub parent base out c.fuel w _ aux
    (rows c parent a b d) v ns p t verified opened matched hg⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestProver
