module
public import FormalProof4FHE.HasteBoots.WhirHonestPackageRun

@[expose] public section
/-! Apply the package generator to compiled arithmetic completeness. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirHonestPackageSampler (left right)
open WhirHonestPackageRun (InputPlan program Linked)
open WhirHonestCompiledFields (Checks br ks)
open WhirHonestLoop (Run)
noncomputable section

variable (u : Fixed) (x : InputPlan u) (w : World)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (h : Header) (v : ℕ → K) (ns : Nonces)

def parent := WhirHonestCompiledFields.parent u (left x) (right x) w aux l h

open WhirGroundQueries (answer)
open WhirHonestStageFailure (Failure)

theorem success :
    (∃ out log, Run w (program u x) out log) ↔
      (∃ head, answer (WhirHonestPrelude.run u) w = some head) ∧
      ¬ Failure u.base.d u.base.fuel w _ u.aux x.br ∧
      ¬ Failure u.base.d u.base.fuel w _ u.aux x.ks := by
  rw [← WhirHonestPackageSampler.success u.base.d u.base.fuel u.aux x]
  constructor
  · rintro ⟨⟨⟨p,body⟩,pkg⟩,log,ok⟩
    obtain ⟨hit,out,_⟩ := (WhirHonestPackageRun.exact_run u x).mp ok
    exact ⟨⟨_,hit⟩,pkg,_,WhirHonestCombined.observed w out⟩
  · rintro ⟨⟨⟨p,body⟩,hit⟩,pkg,log,ok⟩
    exact ⟨((p,body),pkg),_,(WhirHonestPackageRun.exact_run u x).mpr
      ⟨hit,congrArg Prod.fst ok,rfl⟩⟩

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent u x w aux l h)
  result : u.claim.output = WhirPbsRelation.result u.claim
  generated : let p := parent u x w aux l h
              ∃ body obs, Run w (program u x) ((p,body),packets u.base.reg p) obs
  routes : WhirHonestPackageFields.Routes x
  readers : Linked u x (parent u x w aux l h) w
  checks : Checks u (left x) (right x) (parent u x w aux l h)

theorem verified (ok : Valid u x w aux l h) :
    WhirHonestCompiledFields.Valid u (left x) (right x) w aux l h := by
  obtain ⟨_,_,run⟩ := ok.generated
  exact ⟨ok.template,ok.result,WhirHonestPackageRun.data u x run ok.routes ok.readers,ok.checks⟩

theorem grouped (early : Early l) (ok : Valid u x w aux l h) :
    complete aux l w (compiled u) h u.aux (br u (left x)) (ks u (right x)) v ns ↔
      draws aux l w (compiled u) h u.aux (br u (left x)) (ks u (right x)) v ns ∧
      Clean aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) :=
  WhirHonestCompiledFields.grouped u (left x) (right x) w aux l h v ns early
    (verified u x w aux l h ok)

theorem single (ok : Valid u x w aux standalone h) :
    complete aux standalone w (compiled u) h u.aux (br u (left x)) (ks u (right x)) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u (left x)) (ks u (right x)) v ns :=
  WhirHonestCompiledFields.single u (left x) (right x) w aux h v ns
    (verified u x w aux standalone h ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage
