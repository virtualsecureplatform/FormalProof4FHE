module
public import FormalProof4FHE.HasteBoots.WhirHonestWireTrees

@[expose] public section
/-! Relate the installed packet to the stage inputs even after reader
configuration, registry replacement and PBS compilation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireEntry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestStageRegistry (Ready entry)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestQueryState (finish)
open WhirRootRegistration (packets root)
open WhirAuxFork (Parent)
open WhirHonestCommitPlan (Fields)
open WhirStageReader (Package Spec)
open WhirLookupRegistration (Setup)
open WhirHonestPackageSampler (Recipe)
open WhirOtp (Memory)
open scoped Classical
noncomputable section

def heads {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pkg : Package l z s t n m k) := (pkg.left.payload.head,pkg.right.payload.head)

theorem sampled {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (w : World) (x : Recipe l z s t n m k)
    (ready : Ready pr fuel a w x) :
    heads (entry pr fuel a w x) = (x.br.head,x.ks.head) := by
  obtain ⟨obs,run⟩ := (WhirHonestStageRegistry.exact_entry pr fuel a w x).mpr ready
  obtain ⟨⟨b,d⟩,ok,eq⟩ := (WhirHonestPackageSampler.exact_run pr fuel a x).mp run
  obtain ⟨_,_,one,two,_⟩ := (WhirHonestStagePair.split _ _ _ _ _).mp ok
  have lft := (WhirHonestStageSampler.exact_run _ _ _ _ _).mp one
  have rgt := (WhirHonestStageSampler.exact_run _ _ _ _ _).mp two
  rw [eq]
  let pkg := WhirHonestPackageSampler.fill x (b,d)
  have same := WhirHonestPackageWriter.payloads a pkg (WhirHonestPackageSampler.left x)
    (WhirHonestPackageSampler.right x) x.flags
  unfold heads WhirHonestPackageSampler.assemble
  rw [same.1,same.2]
  change (b.head,d.head) = _
  rw [lft.1,rgt.1]
  rfl

variable (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k)
    (key : Digest) (w : World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (a : Parent)

private theorem installed (eq : root a = key)
    (room : let v := WhirHonestReaderFixed.fixed w u
            Within v key (entry v.base.d v.base.fuel v.aux w (WhirHonestReaderFixed.recipe w u x))) :
    let v := WhirHonestReaderFixed.fixed w u
    let p := (WhirHonestQueryTape.family u x h key w).2
    heads (packets (compiled (WhirHonestQuerySelector.writeRoots v p rs)).reg a) =
      heads (entry v.base.d v.base.fuel v.aux w (WhirHonestReaderFixed.recipe w u x)) := by
  intro v p
  let y := WhirHonestReaderFixed.recipe w u x
  let pkg := entry v.base.d v.base.fuel v.aux w y
  change heads (packets (WhirHonestRegistryUpdate.update v.base.reg
    (WhirHonestAdaptiveRisk.placed v p).1 key) a) = _
  rw [WhirHonestRegistryUpdate.packet,ite_eq_left eq]
  change heads (if ok : Within v key pkg then
      (⟨pkg,ok⟩ : {q // Within v key q}) else ⟨_,WhirHonestRegistryPlacement.original v key⟩).1 = _
  rw [dite_eq_left room]

theorem selected (j : Job u) (eq : root a = j.key)
    (ready : Ready u.base.d u.base.fuel u.aux w (plan u j)) :
    let t := WhirHonestReaderTape.recorded (fixed u j) (plan u j) w
    heads (packets (compiled (finish u (j,t) rs)).reg a) = (j.seed.br.head,j.seed.ks.head) := by
  intro t
  let v := WhirHonestReaderFixed.fixed t (fixed u j)
  let y := WhirHonestReaderFixed.recipe t (fixed u j) (plan u j)
  have room : Within v j.key (entry v.base.d v.base.fuel v.aux t y) := ⟨le_rfl,le_rfl⟩
  have ok := (WhirHonestReaderTape.messages (fixed u j) (plan u j) w ready).1
  exact (installed (fixed u j) (plan u j) j.h j.key t rs a eq room).trans
    (sampled v.base.d v.base.fuel v.aux t y ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestWireEntry
