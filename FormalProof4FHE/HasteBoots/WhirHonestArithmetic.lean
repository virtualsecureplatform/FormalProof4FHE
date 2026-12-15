module
public import FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic

@[expose] public section
/-! Pass the generated arithmetic directly to the compiled prover.
No separate gate-memory witness or assembled slot check is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestArithmetic
open InputIndexedOracle
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirAuxFork (Parent)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirHonestStageInputs (Prover)
open WhirHonestStageArithmetic (Written leaves trace terminal folds issued)
open WhirHonestBaseCircuit (Arithmetic Template)
open WhirHonestBranches (parent br ks)
open WhirRootRegistration (packets)
open WhirGkrTree (Nonzero)
open WhirHonestBaseRows (claim)
open WhirClaimWords (encode decoded)
noncomputable section

variable {s t : WhirLookupRegistration.Setup} {n m k : ℕ}

def words (a : Memory) (p : WhirGkrCircuit.Plan s t n m k)
    (flags : Fin 2 → Fin 4 → Bool) : WhirAuxWire.Pair :=
  ![encode (claim a (WhirGkrCircuit.spec p).br) (flags 0),
    encode (claim a (WhirGkrCircuit.spec p).ks) (flags 1)]

variable (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
    (d : Prover (compiled u).ks (compiled u).rr) (p : Parent)

structure Messages : Prop where
  left : Written u.aux (packets u.base.reg p).left u.base.d b
  right : Written u.aux (packets u.base.reg p).right u.base.d d
  brNonzero : ∀ i, Nonzero (leaves (packets u.base.reg p).left b) i
  ksNonzero : ∀ i, Nonzero (leaves (packets u.base.reg p).right d) i
  claims : let plan := (packets u.base.reg p).job.layout.plan
           ∃ flags, plan.claims = words u.aux plan flags

theorem arithmetic (h : Messages u b d p) : Arithmetic (assignment u) p := by
  obtain ⟨flags,eq⟩ := h.claims
  refine ⟨h.left.mask,h.right.mask,
    ⟨folds _ _ _ _ h.left,folds _ _ _ _ h.right⟩,
    ⟨terminal _ _ _ _ h.left,terminal _ _ _ _ h.right⟩,
    ⟨trace _ _ _ _ h.left h.brNonzero,trace _ _ _ _ h.right h.ksNonzero,?_,?_⟩⟩
  · exact (congrArg (fun w : WhirAuxWire.Pair => WhirMultiProof.extValue (w 0)) eq).trans
      (decoded _ (flags 0))
  · exact (congrArg (fun w : WhirAuxWire.Pair => WhirMultiProof.extValue (w 1)) eq).trans
      (decoded _ (flags 1))

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (v : ℕ → K) (ns : Nonces)

structure Valid : Prop where
  template : Template (assignment u) (parent aux l w h u b d)
  result : u.claim.output = WhirPbsRelation.result u.claim
  messages : Messages u b d (parent aux l w h u b d)

theorem verified (ok : Valid u b d aux l w h) :
    WhirHonestBranches.Valid aux l w h u b d :=
  ⟨WhirHonestBaseCircuit.separated _ _ ok.template,
   ⟨_,WhirHonestBaseCircuit.base _ _ ok.template (arithmetic u b d _ ok.messages)⟩,
   ok.result,issued _ _ _ _ ok.messages.left,issued _ _ _ _ ok.messages.right⟩

theorem grouped (early : Early l) (ok : Valid u b d aux l w h) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirHonestBranches.grouped aux l w h u b d v ns early (verified u b d aux l w h ok)

theorem single (ok : Valid u b d aux standalone w h) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirHonestBranches.single aux w h u b d v ns (verified u b d aux standalone w h ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestArithmetic
