module
public import FormalProof4FHE.HasteBoots.HayateWideSplit

@[expose] public section
/-! Route either part of a superposed address to the correct oracle.
On digest addresses the private register holds the remaining response.
On challenge addresses the auxiliary query leaves a uniform register invariant. -/
namespace FormalProof4FHE.HasteBoots.HayateWide

open NativeRootMessage (Digest)
open HayatePurification (Hash)
open HayateWave (Wave amp mass cut)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTwoOracles (Op Program)
open HayateAverage (mean)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {D X Y T R : Type}
variable [AddCommGroup Y] [AddCommGroup T] (e : Y ≃+ Digest × T)


open HayateWorkspace (attach)
open HayateTableQuery (ask)

def switch : State D X Y R → State D X Y R
  | ((x,a),(.inl d,t),r) => ((x,a),(.inl d,t),r)
  | ((x,a),(.inr z,t),r) => ((z,(e t).1),(.inr x,e.symm (a,(e t).2)),r)

theorem twice (v : State D X Y R) : switch e (switch e v) = v := by
  obtain ⟨⟨x,a⟩,⟨d,t⟩,r⟩ := v
  cases d with
  | inl => rfl
  | inr z => simp [switch]

def exchange (D X R : Type) : Equiv.Perm (State D X Y R) :=
  ⟨switch e,switch e,twice e,twice e⟩

variable [Nonempty D] (u : X → T) (f : D → Y) (h : Hash X)

def gate : Box D Y (State D X Y R) where
  select v := v.2.1.1.elim id (fun _ => Classical.arbitrary D)
  act g := Equiv.prodCongr (Equiv.refl _) (response (table e g 0 u))
  localAt g g' v ok := by
    obtain ⟨a,⟨d,t⟩,r⟩ := v
    cases d with
    | inl i =>
      change g i = g' i at ok
      change (a,(Sum.inl (β := X) i,t+g i),r) = (a,(.inl i,t+g' i),r)
      rw [ok]
    | inr => rfl

variable [Fintype X]

theorem answer (v : Wave (Registers D X Y R)) :
    (ask h ((attach (X × Digest) v ∘ ((gate e u).act f).symm) ∘
      (exchange e D X R).symm)) ∘ (exchange e D X R).symm =
      attach (X × Digest) (v ∘ (response (table e f h u)).symm) := by
  funext z
  obtain ⟨⟨x,a⟩,⟨i,t⟩,r⟩ := z
  cases i with
  | inl d => rfl
  | inr w =>
    change Quantum.cellAmp (X × Digest) * v ((Sum.inr (α := D) w,
      e.symm ((e t).1-h w,(e (e.symm (a,(e t).2))).2) - e.symm (0,u w)),r) =
      Quantum.cellAmp (X × Digest) * v ((.inr w,t - e.symm (h w,u w)),r)
    rw [e.apply_symm_apply,combine]

end
end FormalProof4FHE.HasteBoots.HayateWide
