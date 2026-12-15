module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRegistry

@[expose] public section
/-! Construct a compiled instance with honest readers and a registry
sampled in one world. All placement obligations concern the job layout. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderSetup
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirFixedAssignment (Fixed)
open WhirHonestWorldReader (reader configured)
open WhirHonestPackageSampler (Recipe)
open WhirHonestPackageRun (InputPlan Linked sample)
open WhirHonestStageRegistry (entry registry Ready)
open WhirRootRegistration (packets root)
open WhirHonestLoop (Run)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring honest)
open WhirPbsPlacement (Fits Available)
open WhirPbsCompiler (compile)
open WhirOtp (Memory)
noncomputable section

abbrev Plan (c : Case) (w : World) :=
  Recipe (reader c.l c.d c.fuel w) (reader c.z c.d c.fuel w) c.br c.ks c.n c.m c.k

structure Instance (w : World) where
  c : Case
  claim : Claim
  aux : Memory
  wiring : Digest → Wiring c.m claim.n
  recipes : Digest → Plan c w
  room : ∀ d, Fits (entry c.d c.fuel aux w (recipes d)) claim (honest claim aux (wiring d))
  free : ∀ d, Available (entry c.d c.fuel aux w (recipes d)).job
    (compile claim (honest claim aux (wiring d)))

variable {w : World} (i : Instance w)

def setup : Case :=
  {i.c with
    l := reader i.c.l i.c.d i.c.fuel w
    z := reader i.c.z i.c.d i.c.fuel w
    reg := registry i.c.d i.c.fuel i.aux w i.recipes}

def fixed : Fixed := ⟨setup i,i.claim,i.aux,i.wiring,i.room,i.free⟩

theorem readers : WhirHonestReaderPair.Setup (fixed i) w :=
  ⟨configured i.c.l i.c.d i.c.fuel w,configured i.c.z i.c.d i.c.fuel w⟩

variable (x : Plan i.c w) (p : Parent)

theorem run_iff (matchRoot : i.recipes (root p) = x) :
    (∃ obs, Run w (sample (fixed i) x) (packets (fixed i).base.reg p) obs) ↔
      Ready i.c.d i.c.fuel i.aux w x :=
  WhirHonestStageRegistry.registered i.c.d i.c.fuel i.aux w x i.recipes p matchRoot

theorem linked (matchRoot : i.recipes (root p) = x) (ok : Ready i.c.d i.c.fuel i.aux w x) :
    Linked (fixed i) x p w := by
  obtain ⟨_,h⟩ := (run_iff i x p matchRoot).mpr ok
  exact WhirHonestReaderPair.linked (fixed i) w x (readers i) h

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderSetup
