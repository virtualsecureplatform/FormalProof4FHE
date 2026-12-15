module
public import FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection

@[expose] public section
/-! Compiled completeness with a recipe selected by the auxiliary
commitment and stage packets sampled in the same world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirRootRegistration (root)
open WhirFixedAssignment (compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean)
open WhirHonestPackageSampler (left right)
open WhirHonestPackageFields (Routes)
open WhirHonestCompiledFields (Checks br ks)
open WhirHonestLoop (Run)
open WhirHonestCommitPlan (Fields)
open WhirHonestProducerPair (generate output)
open WhirHonestCompiledPackage (parent)
open WhirHonestCompiledWriter (install commitments)
open WhirHonestReaderSetup (Instance fixed Plan run_iff linked)
open WhirHonestRecipeSelection (FirstOnly choose selected early)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    {w : World} (i : Instance w) (x : Plan i.c w) (h : Fields i.c.index i.c.k)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment (fixed i)) (parent (fixed i) x w aux l h.header)
  result : i.claim.output = WhirPbsRelation.result i.claim
  produced : ∃ b d r s obs, Run w (generate i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed i) x w aux l) b d) (output x r s) obs
  routes : Routes x
  ready : Ready i.c.d i.c.fuel i.aux w x
  checks : Checks (fixed i) (left x) (right x) (parent (fixed i) x w aux l h.header)

theorem verified (matchRoot : i.recipes (root (parent (fixed i) x w aux l h.header)) = x)
    (ok : Valid aux l i x h) :
    ∃ r s, WhirHonestCompiledWriter.Valid (fixed i) x w aux l h r s := by
  obtain ⟨b,d,r,s,obs,run⟩ := ok.produced
  exact ⟨r,s,ok.template,ok.result,⟨b,d,obs,run⟩,ok.routes,
    (run_iff i x _ matchRoot).mpr ok.ready,linked i x _ matchRoot ok.ready,ok.checks⟩

variable (v : ℕ → K) (ns : Nonces)

theorem grouped (first : FirstOnly l) (ok : Valid aux l i (choose aux l i) h) :
    let u := fixed i
    let y := choose aux l i
    complete aux l w (compiled (install u y w aux l h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux l w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns ∧
      Clean aux l w (compiled u) i.aux (br u (left y)) (ks u (right y)) := by
  obtain ⟨r,s,proof⟩ := verified aux l i _ h (selected aux l i h.header first) ok
  exact WhirHonestCompiledWriter.grouped (fixed i) (choose aux l i) w aux l h r s v ns
    (early first) proof

theorem single (ok : Valid aux standalone i (choose aux standalone i) h) :
    let u := fixed i
    let y := choose aux standalone i
    complete aux standalone w (compiled (install u y w aux standalone h)) h.header i.aux
      (br u (left y)) (ks u (right y)) v ns ↔
      draws aux standalone w (compiled u) h.header i.aux (br u (left y)) (ks u (right y)) v ns := by
  obtain ⟨r,s,proof⟩ := verified aux standalone i _ h
    (selected aux standalone i h.header WhirHonestRecipeSelection.single) ok
  exact WhirHonestCompiledWriter.single (fixed i) (choose aux standalone i) w aux h r s v ns proof

end
end FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter
