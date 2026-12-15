module
public import FormalProof4FHE.HasteBoots.WhirHonestPathHeader

@[expose] public section
/-! Compiled completeness using generated table draws, GKR challenges
and terminal frames for both branches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirHonestPackageSampler (left right)
open WhirHonestPackageRun (InputPlan sample program Linked)
open WhirHonestPackageFields (Routes)
open WhirHonestCompiledFields (Checks br ks)
open WhirHonestLoop (Run)
open WhirHonestPreludePair (Path par)
open WhirHonestPathHeader (header Matches roots)
open WhirHonestPackagePrelude (Branches)
open WhirLookupRegistration (Allowed)
noncomputable section

variable (u : Fixed) (x : InputPlan u) (w : World) (path : Path u.base.mode w)

def parent := par u.base.mode w path

structure Generated : Prop where
  allow : Allowed u.base.d u.base.fuel u.base.attempts u.base.br u.base.ks u.base.mode w
  branches : Branches u.base.d u.base.fuel u.base.attempts u.base.mode w path u.aux x
  routes : Routes x
  packageRun : ∃ obs, Run w (sample u x) (packets u.base.reg (parent u w path)) obs

theorem prelude (ok : Generated u x w path) :
    WhirPreludeAudit.Returns w (WhirHonestPrelude.run u) (parent u w path,path.last.body) := by
  obtain ⟨_,run⟩ := ok.packageRun
  exact WhirHonestPackagePrelude.checked u.base.d u.base.fuel u.base.attempts u.base.mode
    w path u.aux x (WhirHonestPrelude.job u) ok.branches ok.routes run rfl ok.allow

theorem executed (ok : Generated u x w path) :
    let p := parent u w path
    ∃ obs, Run w (program u x) ((p,path.last.body),packets u.base.reg p) obs := by
  obtain ⟨_,run⟩ := ok.packageRun
  exact ⟨_,(WhirHonestPackageRun.exact_run u x).mpr
    ⟨prelude u x w path ok,congrArg Prod.fst run,rfl⟩⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (v : ℕ → K) (ns : Nonces)

def Bound := Matches w path (roots aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)))

theorem bound_iff :
    Bound u x w path aux l ↔
      parent u w path = WhirHonestCompiledPackage.parent u x w aux l (header w path) :=
  (WhirHonestPathHeader.parent_iff aux l w (compiled u) u.aux
    (br u (left x)) (ks u (right x)) path).symm

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent u w path)
  result : u.claim.output = WhirPbsRelation.result u.claim
  generated : Generated u x w path
  bound : Bound u x w path aux l
  readers : Linked u x (parent u w path) w
  checks : Checks u (left x) (right x) (parent u w path)

theorem verified (ok : Valid u x w path aux l) :
    WhirHonestCompiledPackage.Valid u x w aux l (header w path) := by
  have eq := (bound_iff u x w path aux l).mp ok.bound
  constructor
  · rw [← eq]; exact ok.template
  · exact ok.result
  · rw [← eq]; exact ⟨path.last.body,executed u x w path ok.generated⟩
  · exact ok.generated.routes
  · rw [← eq]; exact ok.readers
  · rw [← eq]; exact ok.checks

theorem grouped (early : Early l) (ok : Valid u x w path aux l) :
    complete aux l w (compiled u) (header w path) u.aux (br u (left x)) (ks u (right x)) v ns ↔
      draws aux l w (compiled u) (header w path) u.aux (br u (left x)) (ks u (right x)) v ns ∧
      Clean aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) :=
  WhirHonestCompiledPackage.grouped u x w aux l _ v ns early (verified u x w path aux l ok)

theorem single (ok : Valid u x w path aux standalone) :
    complete aux standalone w (compiled u) (header w path) u.aux (br u (left x)) (ks u (right x)) v ns ↔
      draws aux standalone w (compiled u) (header w path) u.aux (br u (left x)) (ks u (right x)) v ns :=
  WhirHonestCompiledPackage.single u x w aux _ v ns (verified u x w path aux standalone ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr
