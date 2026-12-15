module
public import FormalProof4FHE.HasteBoots.WhirHonestRetarget
public import FormalProof4FHE.HasteBoots.WhirHonestSeedRows

@[expose] public section
/-! Specialize the registry and PBS wiring to the selected digest.
The sampled chains determine the query slots. The first three
commitments and the producer program are preserved. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryFixed
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within fits available)
open WhirHonestRegistryWriter (Sources)
open WhirHonestRetarget (Positions recipe plans)
open WhirHonestRequery (spec)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (br ks)
open WhirHonestCompiledWriter (commitments)
open WhirHonestEarlyRoots (Separate stable producer)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestCommitPlan (Fields)
open WhirHonestGuardedProducer (checked)
open WhirGkrLayout (Chain)
noncomputable section

variable (u : Fixed) (key : Digest) (x : InputPlan u)
    (b : Chain u.base.br u.base.n u.base.m) (d : Chain u.base.ks u.base.n u.base.m)
    (pos : Positions x b d) (room : Within u key x.base)

private theorem gates :
    WhirPbsPlacement.gateEnd (recipe x b d pos).base.job = WhirPbsPlacement.gateEnd x.base.job := by
  change d.stage.loc.gateBase + 5 * WhirLookupLayout.slots u.base.ks.keys +
    3 * (u.base.ks.layers * WhirLookupLayout.slots u.base.ks.keys) = _
  rw [pos.rightPos.loc]
  rfl

def fixed : Fixed where
  base := {u.base with
    pl := x.base.job.layout.left.data.shape.extra
    pk := x.base.job.layout.right.data.shape.extra
    l := spec x.base.left b
    z := spec x.base.right d
    reg := ⟨fun _ => (recipe x b d pos).base,fun _ => (recipe x b d pos).base.left.payload,
      fun _ => (recipe x b d pos).base.right.payload⟩}
  claim := u.claim
  aux := u.aux
  wiring := fun _ => u.wiring key
  room := fun _ => fits u key _ room
  free := by
    intro _
    have ok := available u key _ room
    exact ⟨ok.1,fun p hp => (gates u x b d pos).le.trans (ok.2 p hp)⟩

abbrev plan : InputPlan (fixed u key x b d pos room) := recipe x b d pos

theorem routes : WhirHonestCheckedRoutes.test (fixed u key x b d pos room).base =
    WhirHonestCheckedRoutes.test u.base :=
  WhirHonestRetarget.routes x b d

theorem rows : WhirHonestSeedRows.test (fixed u key x b d pos room) (plan u key x b d pos room) =
    WhirHonestSeedRows.test u x := rfl

theorem sources (src : Sources u x) :
    Sources (fixed u key x b d pos room) (plan u key x b d pos room) := by
  obtain ⟨l,r,hl,hr,vl,vr⟩ := src
  exact ⟨l,r,WhirHonestEncodedReader.resized _ _ x.base.leftWidth hl,
    WhirHonestEncodedReader.resized _ _ x.base.rightWidth hr,vl,vr⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)

theorem roots (sep : Separate l) (i : Fin 4) (hi : i ≠ 3) :
    commitments (fixed u key x b d pos room) (plan u key x b d pos room) w aux l i =
      commitments u x w aux l i := by
  let f := fixed u key x b d pos room
  refine (congrArg₂ (fun p q => WhirHonestPathHeader.roots aux l w
    (compiled f) f.aux (br f p) (ks f q) i) (plans x b d pos).1 (plans x b d pos).2).trans ?_
  exact (stable aux l w (compiled f) f.aux (br f (left x)) (ks f (right x)) sep i hi).trans
    (stable aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) sep i hi).symm

theorem replay (sep : Separate l) (attempts : ℕ) (h : Fields u.base.index u.base.k) :
    let f := fixed u key x b d pos room
    let y := plan u key x b d pos room
    let bl := x.base.job.layout.plan.left
    let dr := x.base.job.layout.plan.right
    checked u.base.d u.base.fuel attempts u.aux y h (commitments f y w aux l) bl dr =
      checked u.base.d u.base.fuel attempts u.aux x h (commitments u x w aux l) bl dr := by
  intro f y bl dr
  exact (producer u.aux u.base.d u.base.fuel attempts y h _ _ bl dr
    (roots u key x b d pos room aux l w sep)).trans
    (WhirHonestRetarget.program x b d pos u.base.d u.base.fuel attempts u.aux h _ bl dr)

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryFixed
