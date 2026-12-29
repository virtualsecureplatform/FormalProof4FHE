module
public import FormalProof4FHE.HasteBoots.HayateRandomTape
public import FormalProof4FHE.HasteBoots.HayateWorkspace

@[expose] public section
/-!
# One coherent query across both address classes

The response register always receives the whole tape. At a
digest address, a private permutation adds the fixed suffix.
Swap the address and the first 64 response bytes with a uniform
auxiliary register, query the digest table, then swap back. At
challenge addresses the swap is the identity and the extra query
permutes the unused uniform register.
-/
namespace FormalProof4FHE.HasteBoots.HayateMixed

open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateRandomTape (Tail Table join split)
open HayateWave (Wave)
open HayateWorkspace (attach)
open HayatePurification (Hash)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTableQuery (ask)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

abbrev Registers (D X B : Type) := ((D ⊕ X) × Tape) × B
abbrev Space (D X B : Type) := Visible X (Registers D X B)

variable {D X B : Type}

def swap : Space D X B → Space D X B
  | ((x,a),(.inl d,t),b) => ((x,a),(.inl d,t),b)
  | ((x,a),(.inr z,t),b) => ((z,(split t).1),(.inr x,split.symm (a,(split t).2)),b)

theorem twice (v : Space D X B) : swap (swap v) = v := by
  obtain ⟨⟨x,a⟩,⟨d,t⟩,b⟩ := v
  cases d with
  | inl => rfl
  | inr z => simp [swap]

def exchange (D X B : Type) : Equiv.Perm (Space D X B) := ⟨swap,swap,twice,twice⟩

variable [Nonempty D] (y : X → Tail) (f : D → Tape) (h : Hash X)

def gate : Box D Tape (Space D X B) where
  select v := v.2.1.1.elim id (fun _ => Classical.arbitrary D)
  act g := Equiv.prodCongr (Equiv.refl _) (response (join g 0 y))
  localAt g g' v ok := by
    obtain ⟨u,⟨d,t⟩,b⟩ := v
    cases d with
    | inl i =>
      change g i = g' i at ok
      change (u,(Sum.inl (β := X) i,t+g i),b) = (u,(.inl i,t+g' i),b)
      rw [ok]
    | inr => rfl

variable [Fintype X]

theorem answer (v : Wave (Registers D X B)) :
    (ask h ((attach (X × Digest) v ∘ ((gate y).act f).symm) ∘ (exchange D X B).symm)) ∘
      (exchange D X B).symm = attach (X × Digest) (v ∘ (response (join f h y)).symm) := by
  funext z
  obtain ⟨⟨x,a⟩,⟨i,t⟩,b⟩ := z
  cases i with
  | inl d => rfl
  | inr u =>
    change Quantum.cellAmp (X × Digest) * v ((Sum.inr (α := D) u,
      split.symm ((split t).1-h u,(split (split.symm (a,(split t).2))).2) - split.symm (0,y u)),b) =
      Quantum.cellAmp (X × Digest) * v ((.inr u,t - split.symm (h u,y u)),b)
    rw [split.apply_symm_apply,HayateRandomTape.combine]

end
end FormalProof4FHE.HasteBoots.HayateMixed
