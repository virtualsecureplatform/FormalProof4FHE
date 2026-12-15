module
public import FormalProof4FHE.HasteBoots.WhirHonestCombined

@[expose] public section
/-! Compiled arithmetic completeness from plans and local executions.
No tail or ambient observation history is an input. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompiledFields
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirHonestPointers (Plan input)
open WhirHonestResolved (prover batch written)
open WhirHonestDeepFields (Fits Regular)
open WhirHonestLogs (Local)
open WhirHonestCombined (log agrees prelude fields)
open WhirHonestPrelude (job)
open WhirHonestRetries (ValidPadding)
open WhirHonestPadding (Avoids)
open WhirHonestArithmetic (words)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirAuxFork (Parent)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirGroundQueries (answer)
noncomputable section

variable (u : Fixed) (b : Plan (compiled u).br (compiled u).rl)
    (d : Plan (compiled u).ks (compiled u).rr) (p : Parent) (w : World)

def left := prover u.base.d (packets u.base.reg p).left b
def right := prover u.base.d (packets u.base.reg p).right d

structure Data : Prop where
  hit : ∃ body, answer (WhirHonestPrelude.run u) w = some (p,body)
  br : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).left b w
  ks : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).right d w
  claims : let plan := (job u p).layout.plan
           ∃ flags, plan.claims = words u.aux plan flags

structure Checks : Prop where
  brDeep : Fits b.v (batch u.base.d (packets u.base.reg p).left)
  ksDeep : Fits d.v (batch u.base.d (packets u.base.reg p).right)
  brPad : Avoids b (job u p).layout.plan.left.stage.draws
  ksPad : Avoids d (job u p).layout.plan.right.stage.draws

theorem automatic (bl : Regular (batch u.base.d (packets u.base.reg p).left))
    (dr : Regular (batch u.base.d (packets u.base.reg p).right))
    (bp : ValidPadding b) (dp : ValidPadding d) : Checks u b d p :=
  ⟨WhirHonestDeepFields.regular _ _ bl,WhirHonestDeepFields.regular _ _ dr,
    WhirHonestPadding.automatic _ _ bp,WhirHonestPadding.automatic _ _ dp⟩

theorem executed (h : Data u b d p w) :
    ∃ body, WhirHonestLoop.Run w (WhirHonestCombined.program u) (p,body) (log w u p) := by
  obtain ⟨body,ok⟩ := h.hit
  exact ⟨body,WhirHonestCombined.combined w u p ok h.br h.ks⟩

theorem transcript (h : Data u b d p w) (ok : Checks u b d p) :
    WhirHonestGenerated.Transcript u (left u b p) (right u d p) p w (log w u p) := by
  obtain ⟨_,hit⟩ := h.hit
  obtain ⟨br,ks⟩ := fields w u p h.br h.ks
  exact WhirHonestPrelude.transcript u _ _ p (prelude w u p hit) (agrees w u p)
    (written _ _ _ _ _ br ok.brDeep) (written _ _ _ _ _ ks ok.ksDeep)
    ok.brPad ok.ksPad h.claims

theorem pair (h : Data u b d p w) :
    WhirStageAudit.Pair u.base.l u.base.z u.base.d u.base.fuel (packets u.base.reg)
      p w (log w u p) := by
  obtain ⟨br,ks⟩ := fields w u p h.br h.ks
  exact ⟨WhirHonestStageRun.draws _ _ _ _ _ br.emitted (agrees w u p),
    WhirHonestStageRun.draws _ _ _ _ _ ks.emitted (agrees w u p)⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (h : Header) (v : ℕ → K) (ns : Nonces)

def parent := WhirHonestHistograms.parent aux l w h u (input b) (input d)
def br := WhirHonestHistograms.br u (input b)
def ks := WhirHonestHistograms.ks u (input d)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent u b d w aux l h)
  result : u.claim.output = WhirPbsRelation.result u.claim
  data : Data u b d (parent u b d w aux l h) w
  checks : Checks u b d (parent u b d w aux l h)

theorem verified (ok : Valid u b d w aux l h) :
    WhirHonestGenerated.Valid u (left u b (parent u b d w aux l h))
      (right u d (parent u b d w aux l h)) aux l w h :=
  ⟨ok.template,ok.result,⟨_,transcript u b d _ w ok.data ok.checks⟩⟩

theorem grouped (early : Early l) (ok : Valid u b d w aux l h) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) := by
  have done := WhirHonestGenerated.grouped u _ _ aux l w h v ns early (verified u b d w aux l h ok)
  exact done

theorem single (ok : Valid u b d w aux standalone h) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns := by
  have done := WhirHonestGenerated.single u _ _ aux w h v ns (verified u b d w aux standalone h ok)
  exact done

end
end FormalProof4FHE.HasteBoots.WhirHonestCompiledFields
