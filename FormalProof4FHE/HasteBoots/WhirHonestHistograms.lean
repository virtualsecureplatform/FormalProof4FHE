module
public import FormalProof4FHE.HasteBoots.WhirHonestEntries

@[expose] public section
/-! Generate both blind slots and ordinary histogram cells from
the lookup entries chosen before the parent commitment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestHistograms
open InputIndexedOracle
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
open WhirPbsTransfer (Separate original)
open WhirHonestEntries (row Honest checks)
open WhirRootRegistration (packets)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (u : Fixed) (b : WhirHonestEntries.Input (compiled u).br)
    (d : WhirHonestEntries.Input (compiled u).ks) (v : ℕ → K) (ns : Nonces)

def br := WhirHonestRegistered.br u (row b u.aux)
def ks := WhirHonestRegistered.ks u (row d u.aux)
def parent := WhirHonestRegistered.parent aux l w h u (row b u.aux) (row d u.aux)

structure Valid : Prop where
  sep : Separate (assignment u) (parent aux l w h u b d)
  base : ∃ mem, WhirRadixRows.Valid (original (assignment u) (parent aux l w h u b d)) u.aux mem
  right : u.claim.output = WhirPbsRelation.result u.claim
  leftSource : Honest b u.aux (packets (compiled u).reg (parent aux l w h u b d)).left (compiled u).d
  rightSource : Honest d u.aux (packets (compiled u).reg (parent aux l w h u b d)).right (compiled u).d

theorem verified (ok : Valid aux l w h u b d) :
    WhirHonestRegistered.Valid aux l w h u (row b u.aux) (row d u.aux) := by
  obtain ⟨mem,base⟩ := ok.base
  have valid := (WhirPbsTransfer.compiled (assignment u) _ ok.sep base).mpr ok.right
  exact ⟨ok.sep,ok.base,ok.right,checks u.aux (compiled u) (parent aux l w h u b d) b d _
    valid ok.leftSource ok.rightSource⟩

theorem grouped (early : Early l) (ok : Valid aux l w h u b d) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirHonestRegistered.grouped aux l w h u _ _ v ns early (verified aux l w h u b d ok)

theorem single (ok : Valid aux standalone w h u b d) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirHonestRegistered.single aux w h u _ _ v ns (verified aux standalone w h u b d ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestHistograms
