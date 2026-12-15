module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols

@[expose] public section
/-! Compiled completeness for the encoded reader, with no restrictions
on the two DEEP points. The selected source must still have valid padding. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter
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
open WhirHonestReaderSetup (fixed Plan)
open WhirHonestEncodedSetup (Inputs build checks)
open WhirHonestRecipeSelection (FirstOnly choose selected)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    {w : World} (i : Inputs w) (x : Plan (build i).c w) (h : Fields i.c.index i.c.k)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment (fixed (build i))) (parent (fixed (build i)) x w aux l h.header)
  result : i.claim.output = WhirPbsRelation.result i.claim
  produced : ∃ b d r s obs, Run w (generate i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed (build i)) x w aux l) b d) (output x r s) obs
  routes : WhirHonestCheckedRoutes.test i.c = true
  ready : Ready i.c.d i.c.fuel i.aux w x
  brPadding : ValidPadding (left x)
  ksPadding : ValidPadding (right x)

theorem verified (first : FirstOnly l) (ok : Valid aux l i (choose aux l (build i)) h) :
    WhirHonestRegisteredWriter.Valid aux l (build i) (choose aux l (build i)) h :=
  ⟨ok.template,ok.result,ok.produced,WhirHonestCheckedRoutes.automatic (build i) ok.routes _,
    ok.ready,checks i _ _ (selected aux l (build i) h.header first) ok.ready ok.brPadding ok.ksPadding⟩

variable (v : ℕ → K) (ns : Nonces)

theorem grouped (first : FirstOnly l) (ok : Valid aux l i (choose aux l (build i)) h) :
    let u := fixed (build i)
    let y := choose aux l (build i)
    complete aux l w (compiled (install u y w aux l h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux l w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns ∧
      Clean aux l w (compiled u) i.aux (br u (left y)) (ks u (right y)) :=
  WhirHonestRegisteredWriter.grouped aux l (build i) h v ns first (verified aux l i h first ok)

theorem single (ok : Valid aux standalone i (choose aux standalone (build i)) h) :
    let u := fixed (build i)
    let y := choose aux standalone (build i)
    complete aux standalone w (compiled (install u y w aux standalone h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux standalone w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns :=
  WhirHonestRegisteredWriter.single aux (build i) h v ns
    (verified aux standalone i h WhirHonestRecipeSelection.single ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter
