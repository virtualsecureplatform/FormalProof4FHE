module
public import FormalProof4FHE.HasteBoots.HayateInitial

@[expose] public section
/-!
# Extension openings on the PQ128 schedules

The main prover sends three extension roots, the switching prover two.
The last polynomial is a table on the six-dimensional Boolean cube.
The round number used in each WHE1 leaf belongs to the word opened,
including the final comparison.
-/
namespace FormalProof4FHE.HasteBoots.HayateSuffix

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (rounds)
open HayateRounds (schedule)
open HayateWhir (Frame)
open HayateWhirScript (Proof)
open HayateFront (keyTail mainTail)
open HayateSumcheck (Messages)
open HayateBlocks (Access later)
open HayateMultiproof (Opening)
open HayateLeaves (Reply Tree Sextic)
open WhirClassicalRounds (factor indexBits draws)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open LiftWhirAndGkr (round7AgreementUpper)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable (prof : Protocol16BlowupProfile) (lift : Bool) (i k d : ℕ)

abbrev bits := indexBits (schedule prof true lift) i

structure Shape : Prop where
  existsAt : i < rounds prof lift
  width : factor (schedule prof true lift) i = k
  vars : (schedule prof true lift).roundVars i - factor (schedule prof true lift) i = d
  small : d ≤ 18

theorem dimensions :
    Shape prof true 1 4 14 ∧ Shape prof true 2 4 10 ∧ Shape prof true 3 4 6 ∧
    Shape prof false 1 3 8 ∧ Shape prof false 2 2 6 := by
  cases prof <;> exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩⟩

structure Layer (k : ℕ) where
  tree : Tree
  msg : Messages k
  reply : Reply (Fin (2^k) → Sextic)

variable {prof lift i k d} (ctx : Digest) (s : Shape prof lift i k d) (x : Layer k)

def Shape.params (h : Shape prof lift i k d) :
    HayateFold.Params (bits prof lift i) k d
      (round7AgreementUpper ((schedule prof true lift).roundLogInvRate i)) := by
  rw [← h.vars,← h.width]
  exact HayateFold.params prof true lift ⟨i,h.existsAt⟩

def access (prof : Protocol16BlowupProfile) (lift : Bool) (i : ℕ) (x : Layer k) :
    Access (bits prof lift i) k :=
  later _ k ctx i x.tree x.reply

def frame : Frame (bits prof lift i) k d (draws (schedule prof true lift) i) :=
  ⟨_,s.params,(HayateFold.sizes prof true lift ⟨i,s.existsAt⟩).2.2.2,
    HayateProfiles.draws_bound prof lift ⟨i,s.existsAt⟩,
    ((HayateProfiles.shape prof lift).2 ⟨i,s.existsAt⟩).2,
    (access ctx prof lift i x).frozen,x.msg,s.small⟩

def target (v : Fin 64 → K) : HayateCandidates.Row := fun i => if h : i < 64 then v ⟨i,h⟩ else 0

theorem entry (v : Fin 64 → K) (i : Fin (2^6)) : target v i.val = v i :=
  dite_eq_left i.isLt

structure Main where
  first : Layer 4
  second : Layer 4
  third : Layer 4
  a : K
  b : K
  poly : Fin 64 → K

structure Key where
  first : Layer 3
  second : Layer 2
  a : K
  poly : Fin 64 → K

variable (prof) (m : Main) (v : Key)

def Main.proof : Proof 18 mainTail :=
  .next (frame ctx (dimensions prof).1 m.first) m.a
    (.next (frame ctx (dimensions prof).2.1 m.second) m.b
      (.last (frame ctx (dimensions prof).2.2.1 m.third) (target m.poly)))

def Key.proof : Proof 11 keyTail :=
  .next (frame ctx (dimensions prof).2.2.2.1 v.first) v.a
    (.last (frame ctx (dimensions prof).2.2.2.2 v.second) (target v.poly))

def Main.auth : Opening (m.proof prof ctx) :=
  .next _ _ (access ctx prof true 1 m.first) rfl
    (.next _ _ (access ctx prof true 2 m.second) rfl
      (.last _ _ (access ctx prof true 3 m.third) rfl))

def Key.auth : Opening (v.proof prof ctx) :=
  .next _ _ (access ctx prof false 1 v.first) rfl
    (.last _ _ (access ctx prof false 2 v.second) rfl)

variable (final : Cache)

def Main.loss :=
  m.first.tree.changed (bits prof true 1) final ∨
  m.second.tree.changed (bits prof true 2) final ∨
  m.third.tree.changed (bits prof true 3) final

def Key.loss :=
  v.first.tree.changed (bits prof false 1) final ∨ v.second.tree.changed (bits prof false 2) final

theorem Main.loss_eq : (m.auth prof ctx).loss final = m.loss prof final := rfl

theorem Key.loss_eq : (v.auth prof ctx).loss final = v.loss prof final := rfl

end
end FormalProof4FHE.HasteBoots.HayateSuffix
