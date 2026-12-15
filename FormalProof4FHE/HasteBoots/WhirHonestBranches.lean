module
public import FormalProof4FHE.HasteBoots.WhirHonestStageInputs

@[expose] public section
/-! Use issued source frames for both branches in the compiled
auxiliary prover. The plans precede commitment of the parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranches
open InputIndexedOracle
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirPbsTransfer (Separate original)
open WhirHonestPointers (input)
open WhirHonestStageInputs (Prover Issued issued)
open WhirRootRegistration (packets)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
    (d : Prover (compiled u).ks (compiled u).rr) (v : ℕ → K) (ns : Nonces)

def br := WhirHonestHistograms.br u (input b.plan)
def ks := WhirHonestHistograms.ks u (input d.plan)
def parent := WhirHonestHistograms.parent aux l w h u (input b.plan) (input d.plan)

structure Valid : Prop where
  sep : Separate (assignment u) (parent aux l w h u b d)
  base : ∃ mem, WhirRadixRows.Valid (original (assignment u) (parent aux l w h u b d)) u.aux mem
  right : u.claim.output = WhirPbsRelation.result u.claim
  leftSource : Issued b u.aux (packets (compiled u).reg (parent aux l w h u b d)).left (compiled u).d
  rightSource : Issued d u.aux (packets (compiled u).reg (parent aux l w h u b d)).right (compiled u).d

theorem verified (ok : Valid aux l w h u b d) :
    WhirHonestHistograms.Valid aux l w h u (input b.plan) (input d.plan) :=
  ⟨ok.sep,ok.base,ok.right,issued u.aux _ _ b ok.leftSource,
    issued u.aux _ _ d ok.rightSource⟩

theorem grouped (early : Early l) (ok : Valid aux l w h u b d) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirHonestHistograms.grouped aux l w h u _ _ v ns early (verified aux l w h u b d ok)

theorem single (ok : Valid aux standalone w h u b d) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirHonestHistograms.single aux w h u _ _ v ns (verified aux standalone w h u b d ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestBranches
