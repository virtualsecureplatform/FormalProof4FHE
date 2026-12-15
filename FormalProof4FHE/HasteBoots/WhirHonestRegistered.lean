module
public import FormalProof4FHE.HasteBoots.WhirHonestMultiplicity

@[expose] public section
/-! Prepare both multiplicity memories before computing the roots.
The lookup hypotheses refer to the original unmodified rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistered
open InputIndexedOracle
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirPbsTransfer (Separate original)
open WhirHonestMultiplicity (Checks row lookups)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (u : Fixed) (b d : Memory) (v : ℕ → K) (ns : Nonces)

def br := row 1 u.aux b (compiled u).br
def ks := row 2 u.aux d (compiled u).ks
def parent := WhirFixedAssignment.parent aux l w h u (br u b) (ks u d)

structure Valid : Prop where
  sep : Separate (assignment u) (parent aux l w h u b d)
  base : ∃ mem, WhirRadixRows.Valid (original (assignment u) (parent aux l w h u b d)) u.aux mem
  right : u.claim.output = WhirPbsRelation.result u.claim
  checks : Checks u.aux (compiled u) (parent aux l w h u b d) b d

theorem verified (ok : Valid aux l w h u b d) :
    WhirFixedAssignment.Valid aux l w h u (br u b) (ks u d) :=
  ⟨ok.sep,ok.base,ok.right,
    (lookups u.aux (compiled u) (parent aux l w h u b d) b d).mpr ok.checks⟩

theorem grouped (early : Early l) (ok : Valid aux l w h u b d) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirFixedAssignment.grouped aux l w h u _ _ v ns early (verified aux l w h u b d ok)

theorem single (ok : Valid aux standalone w h u b d) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirFixedAssignment.single aux w h u _ _ v ns (verified aux standalone w h u b d ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistered
