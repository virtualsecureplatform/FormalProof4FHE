module
public import FormalProof4FHE.HasteBoots.WhirHonestStaticChecks

@[expose] public section
/-! Apply static layout checks to compiled completeness. Layouts with
shared destinations may instead use the source-specific theorem. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStaticWriter
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirFixedAssignment (compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean)
open WhirHonestPackageSampler (left right)
open WhirHonestRetries (ValidPadding)
open WhirHonestCompiledFields (br ks)
open WhirHonestLoop (Run)
open WhirHonestCommitPlan (Fields)
open WhirHonestProducerPair (generate output)
open WhirHonestCompiledPackage (parent)
open WhirHonestCompiledWriter (install commitments)
open WhirHonestReaderSetup (Instance fixed Plan)
open WhirHonestRecipeSelection (FirstOnly choose)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    {w : World} (i : Instance w) (x : Plan i.c w) (h : Fields i.c.index i.c.k)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment (fixed i)) (parent (fixed i) x w aux l h.header)
  result : i.claim.output = WhirPbsRelation.result i.claim
  produced : ∃ b d r s obs, Run w (generate i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed i) x w aux l) b d) (output x r s) obs
  layout : WhirHonestStaticChecks.Layout i.c
  ready : Ready i.c.d i.c.fuel i.aux w x
  brPadding : ValidPadding (left x)
  ksPadding : ValidPadding (right x)

theorem verified (ok : Valid aux l i x h) :
    WhirHonestRegisteredWriter.Valid aux l i x h :=
  ⟨ok.template,ok.result,ok.produced,WhirHonestCheckedRoutes.automatic i ok.layout.routes x,
    ok.ready,WhirHonestStaticChecks.checks i x ok.layout ok.brPadding ok.ksPadding _⟩

variable (v : ℕ → K) (ns : Nonces)

theorem grouped (first : FirstOnly l) (ok : Valid aux l i (choose aux l i) h) :
    let u := fixed i
    let y := choose aux l i
    complete aux l w (compiled (install u y w aux l h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux l w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns ∧
      Clean aux l w (compiled u) i.aux (br u (left y)) (ks u (right y)) :=
  WhirHonestRegisteredWriter.grouped aux l i h v ns first (verified aux l i _ h ok)

theorem single (ok : Valid aux standalone i (choose aux standalone i) h) :
    let u := fixed i
    let y := choose aux standalone i
    complete aux standalone w (compiled (install u y w aux standalone h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux standalone w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns :=
  WhirHonestRegisteredWriter.single aux i h v ns (verified aux standalone i _ h ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestStaticWriter
