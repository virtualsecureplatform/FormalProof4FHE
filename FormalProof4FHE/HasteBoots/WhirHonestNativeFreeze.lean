module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePublic

@[expose] public section
/-! Fix a generated registry and digit layout before drawing the independent submission oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeFreeze
open InputIndexedOracle NativeTranscript
open WhirHonestDecoderCase (freeze)
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
open WhirFixedAssignment (Fixed assignment compiled)
open WhirHonestBaseCircuit (Template)
open WhirHonestArithmetic (Messages)
open WhirHonestStageInputs (Prover)
open WhirHonestHeader (Header)
open WhirHonestCompleteInputs (Inputs)
noncomputable section

abbrev Left (u : Fixed) := Prover (compiled u).br (compiled u).rl
abbrev Right (u : Fixed) := Prover (compiled u).ks (compiled u).rr

variable (u : Fixed) (p : Parent) (b : Left u) (d : Right u)

def specialize : Fixed :=
  ⟨freeze u.base p,u.claim,u.aux,fun _ => u.wiring (root p),fun _ => u.room (root p),
    fun _ => u.free (root p)⟩

structure Prepared : Prop where
  template : Template (assignment u) p
  result : u.claim.output = WhirPbsRelation.result u.claim
  messages : Messages u b d p

theorem transfer (ok : Prepared u p b d) (v : Parent) :
    Prepared (specialize u p) v b d :=
  ⟨⟨ok.template.safe,ok.template.rows⟩,ok.result,
    ⟨ok.messages.left,ok.messages.right,ok.messages.brNonzero,ok.messages.ksNonzero,
      ok.messages.claims⟩⟩

theorem inputs (ok : Prepared u p b d) (h : Header) (w : World) :
    Inputs (specialize u p) b d h w := by
  have data := transfer u p b d ok (WhirHonestCompleteInputs.root (specialize u p) b d h w)
  exact ⟨data.template,data.messages⟩

structure Witness (u : Fixed) where
  parent : Parent
  left : Left u
  right : Right u
  prepared : Prepared u parent left right

open WhirHonestCompiledWriter (Valid install)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestCommitPlan (Fields)

variable (x : InputPlan u) (w : World) {S R : Type} {q e : ℕ} (aux : Auxiliary S R q e)
    (l : WhirHonestLayout.Layout) (h : Fields u.base.index u.base.k)

set_option maxHeartbeats 800000 in
theorem fromWriter (built : ∃ m n, Valid u x w aux l h m n) :
    Nonempty (Witness (install u x w aux l h)) := by
  obtain ⟨m,n,ok⟩ := built
  have g := WhirHonestCompiledWriter.verified u x w aux l h m n ok
  have z := WhirHonestCompiledGkr.verified _ _ _ _ _ _ g
  have f := WhirHonestCompiledPackage.verified _ _ _ _ _ _ z
  have v := WhirHonestCompiledFields.verified _ _ _ _ _ _ _ f
  have y := WhirHonestGenerated.verified _ _ _ _ _ _ _ v
  have a := WhirHonestRetryProver.verified _ _ _ _ _ _ _ y
  exact ⟨⟨_,_,_,⟨a.template,a.result,a.messages⟩⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeFreeze
