module
public import FormalProof4FHE.HasteBoots.WhirHonestHeader

@[expose] public section
/-! Specialize the compiled assignment to an auxiliary memory chosen
before the parent is formed. The wiring can still depend on the root. -/
namespace FormalProof4FHE.HasteBoots.WhirFixedAssignment
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirOodBinding (Auxiliary)
open WhirPbsAssignment (Assignment request)
open WhirPbsRelation (Claim result)
open WhirPbsHonest (Wiring honest)
open WhirPbsPlacement (Fits Available)
open WhirPbsCompiler (compile)
open WhirPbsTransfer (Separate original)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Early Clean)
open WhirHonestHeader (Header finish complete draws)
open WhirHonestChain (Nonces)
open WhirHonestStatement (Lookups)
noncomputable section

structure Fixed where
  base : Case
  claim : Claim
  aux : Memory
  wiring : Digest → Wiring base.m claim.n
  room : ∀ r, Fits (base.reg.template r) claim (honest claim aux (wiring r))
  free : ∀ r, Available (base.reg.template r).job (compile claim (honest claim aux (wiring r)))

def assignment (u : Fixed) : Assignment :=
  ⟨u.base,u.claim,fun _ => u.aux,u.wiring,u.room,u.free⟩

def compiled (u : Fixed) := WhirPbsCase.build (request (assignment u))

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (u : Fixed) (b d : Memory) (v : ℕ → K) (ns : Nonces)

def parent := finish aux l w (compiled u) h u.aux b d

structure Valid : Prop where
  sep : Separate (assignment u) (parent aux l w h u b d)
  base : ∃ mem, WhirRadixRows.Valid (original (assignment u) (parent aux l w h u b d)) u.aux mem
  right : u.claim.output = result u.claim
  lookup : Lookups (compiled u) (parent aux l w h u b d) u.aux b d

theorem grouped (early : Early l) (ok : Valid aux l w h u b d) :
    complete aux l w (compiled u) h u.aux b d v ns ↔
      draws aux l w (compiled u) h u.aux b d v ns ∧ Clean aux l w (compiled u) u.aux b d := by
  obtain ⟨mem,base⟩ := ok.base
  exact WhirHonestHeader.compiled aux l w h u.aux b d v ns (assignment u)
    early rfl ok.sep base ok.right ok.lookup

theorem single (ok : Valid aux standalone w h u b d) :
    complete aux standalone w (compiled u) h u.aux b d v ns ↔
      draws aux standalone w (compiled u) h u.aux b d v ns := by
  rw [grouped aux standalone w h u b d v ns WhirHonestParent.early ok]
  exact and_iff_left (WhirHonestParent.separate aux w (compiled u) u.aux b d)

theorem one_group (early : Early l) (ok : Valid aux l w h u b d)
    (one : ∀ i j, (l.width i).val ≠ 1 → (l.width j).val ≠ 1 → l.order i 0 = l.order j 0) :
    complete aux l w (compiled u) h u.aux b d v ns ↔
      draws aux l w (compiled u) h u.aux b d v ns := by
  rw [grouped aux l w h u b d v ns early ok]
  exact and_iff_left (WhirHonestLayout.one_group l w _ _ one)

end
end FormalProof4FHE.HasteBoots.WhirFixedAssignment
