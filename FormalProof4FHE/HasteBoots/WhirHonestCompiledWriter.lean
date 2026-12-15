module
public import FormalProof4FHE.HasteBoots.WhirHonestProducerPair

@[expose] public section
/-! Construct a proof instance from computed commitments and generated
lookup chains. Only the proof packets change. The registry stays fixed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter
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
open WhirHonestPathHeader (header Matches roots)

open WhirHonestCommitPlan (Fields write path)
open WhirHonestProducerPair (generate output branches)
open WhirHonestCompiledPackage (parent)
open WhirDeltaExecution (Built)
noncomputable section

variable (u : Fixed) (x : InputPlan u) (w : World)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (h : Fields u.base.index u.base.k)

def commitments := roots aux l w (compiled u) u.aux (br u (left x)) (ks u (right x))

def install : Fixed :=
  {u with base := {u.base with mode := write u.base.d u.base.fuel u.aux x h (commitments u x w aux l)}}

variable (r s : Built)

def trace : WhirHonestPreludePair.Path (install u x w aux l h).base.mode w :=
  path u.base.d u.base.fuel u.aux x h (commitments u x w aux l) w r s

theorem attached :
    WhirHonestCompiledGkr.parent (install u x w aux l h) w (trace u x w aux l h r s) =
      parent u x w aux l h.header :=
  (WhirHonestCompiledGkr.bound_iff (install u x w aux l h) x w
    (trace u x w aux l h r s) aux l).mp
    (WhirHonestCommitPlan.matches_roots _ _ _ _ _ _ _ _ _)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent u x w aux l h.header)
  result : u.claim.output = WhirPbsRelation.result u.claim
  produced : ∃ b d obs, Run w (generate u.base.d u.base.fuel u.base.attempts u.aux x h
    (commitments u x w aux l) b d) (output x r s) obs
  routes : Routes x
  packageRun : ∃ obs, Run w (sample u x) (packets u.base.reg (parent u x w aux l h.header)) obs
  readers : Linked u x (parent u x w aux l h.header) w
  checks : Checks u (left x) (right x) (parent u x w aux l h.header)

theorem verified (ok : Valid u x w aux l h r s) :
    WhirHonestCompiledGkr.Valid (install u x w aux l h) x w (trace u x w aux l h r s) aux l := by
  have eq := attached u x w aux l h r s
  obtain ⟨b,d,obs,run⟩ := ok.produced
  constructor
  · rw [eq]; exact ⟨ok.template.safe,ok.template.rows⟩
  · exact ok.result
  · constructor
    · exact True.intro
    · exact branches u.base.d u.base.fuel u.base.attempts u.aux x h
        (commitments u x w aux l) b d run
    · exact ok.routes
    · rw [eq]; exact ok.packageRun
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [eq]; exact ok.readers
  · rw [eq]; exact ⟨ok.checks.brDeep,ok.checks.ksDeep,ok.checks.brPad,ok.checks.ksPad⟩

variable (v : ℕ → K) (ns : Nonces)

theorem grouped (early : Early l) (ok : Valid u x w aux l h r s) :
    complete aux l w (compiled (install u x w aux l h)) h.header u.aux
      (br u (left x)) (ks u (right x)) v ns ↔
      draws aux l w (compiled u) h.header u.aux (br u (left x)) (ks u (right x)) v ns ∧
      Clean aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) :=
  WhirHonestCompiledGkr.grouped (install u x w aux l h) x w (trace u x w aux l h r s)
    aux l v ns early (verified u x w aux l h r s ok)

theorem single (ok : Valid u x w aux standalone h r s) :
    complete aux standalone w (compiled (install u x w aux standalone h)) h.header u.aux
      (br u (left x)) (ks u (right x)) v ns ↔
      draws aux standalone w (compiled u) h.header u.aux (br u (left x)) (ks u (right x)) v ns :=
  WhirHonestCompiledGkr.single (install u x w aux standalone h) x w
    (trace u x w aux standalone h r s) aux v ns (verified u x w aux standalone h r s ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter
