module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe

@[expose] public section
/-! Before the oracle run, use the same encoded designs for the registry
and the producer. Templates and sources agree by construction. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryInputs
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestEncodedReader (Bank spec uses)
open WhirHonestEncodedRecipe (Design recipe)
open WhirHonestRegistryPlacement (Within original)
open WhirHonestRegistryWriter (Sources)
open WhirPbsRelation (Claim result)
open WhirPbsHonest (Wiring honest)
open WhirPbsPlacement (Fits Available)
open WhirPbsCompiler (compile)
open WhirRootRegistration (Registry root)
open WhirOtp (Memory)
noncomputable section

abbrev Seed (c : Case) (b : Bank c.rl) (d : Bank c.rr) :=
  Design (spec c.l b) (spec c.z d) c.br c.ks c.n c.m c.k b d

structure Inputs where
  c : Case
  claim : Claim
  aux : Memory
  wiring : Digest → Wiring c.m claim.n
  br : Bank c.rl
  ks : Bank c.rr
  designs : Digest → Seed c br ks
  room : ∀ r, Fits (designs r).base claim (honest claim aux (wiring r))
  free : ∀ r, Available (designs r).base.job (compile claim (honest claim aux (wiring r)))

variable (i : Inputs)

def registry : Registry (spec i.c.l i.br) (spec i.c.z i.ks) i.c.br i.c.ks i.c.n i.c.m i.c.k where
  template r := (i.designs r).base
  left a := (i.designs (root a)).base.left.payload
  right a := (i.designs (root a)).base.right.payload

def setup : Case :=
  {i.c with l := spec i.c.l i.br, z := spec i.c.z i.ks, reg := registry i}

def fixed : Fixed := ⟨setup i,i.claim,i.aux,i.wiring,i.room,i.free⟩

def plans (r : Digest) : InputPlan (fixed i) := recipe (i.designs r)

theorem space (r : Digest) : Within (fixed i) r (plans i r).base :=
  original (fixed i) r

theorem sources (r : Digest) : Sources (fixed i) (plans i r) :=
  ⟨i.br,i.ks,uses _ _,uses _ _,rfl,rfl⟩

theorem routes : WhirHonestCheckedRoutes.test (fixed i).base = WhirHonestCheckedRoutes.test i.c :=
  rfl

theorem rows (r : Digest) :
    WhirHonestSeedRows.test (fixed i) (plans i r) = true ↔
      ∀ j, let eq := (i.designs r).base.job.layout.plan.template.equations j
           eq.gate = [] ∧ eq.constant = -WhirOtp.eval i.aux eq.aux :=
  decide_eq_true_iff

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryInputs
