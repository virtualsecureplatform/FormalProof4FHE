module
public import FormalProof4FHE.HasteBoots.WhirHonestBase

@[expose] public section
/-! Complete a round from its sumcheck and exchange outputs. The opening
depends on the resulting indices, while the committed trees do not. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRound
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirOodBinding (Edge)
open WhirForkExecution (Check)
open WhirGroundQueries (answer)
open WhirProofLoop (Stage Output after execute roundProgram)
open WhirProofRounds (exchange authenticate)
open WhirHonestPrepare (success)
open WhirHonestSiblings (Shape)
noncomputable section

variable {S R : Type} {b k d t g : ℕ} (w : World) (round fuel q : ℕ)
    (edge : Edge S R q b k d t g) (s : State K) (pre : Input) (stage : Stage k) (o : Output k)

def Prefix :=
  answer (execute edge.profile round fuel k stage.checks 0 pre s.sigma) w = some o.trace ∧
  answer (exchange edge.profile round fuel b t g stage.msg (after pre o)) w = some o.reply

theorem sampled (size : b ≤ 32) (pos : 0 < t)
    (h : Prefix w round fuel q edge s pre stage o) : Shape b o.reply.queries.unique :=
  WhirHonestQueries.exchanged (w := w) (pr := edge.profile) (round := round) (fuel := fuel)
    (msg := stage.msg) (pre := after pre o) (out := o.reply) (g := g) size pos ⟨h.2,List.Sublist.refl _⟩

theorem complete (opening : List ℕ → Check Unit)
    (h : Prefix w round fuel q edge s pre stage o)
    (ok : answer (opening o.reply.queries.unique) w = some ()) :
    answer (roundProgram round fuel q edge s pre stage opening) w = some o := by
  rw [roundProgram,success]
  refine ⟨o.trace,h.1,?_⟩
  rw [success]
  refine ⟨o.reply,h.2,?_⟩
  rw [success]
  exact ⟨(),ok,rfl⟩

theorem extension (ctx : Digest) (data : ℕ → Fin (2^k) → WhirMultiProof.Quartic)
    (size : b ≤ 32) (pos : 0 < t) (h : Prefix w round fuel q edge s pre stage o) :
    answer (roundProgram round fuel q edge s pre stage fun js =>
      authenticate ctx (WhirHonestTree.root w (fun i => WhirMultiProof.ext ctx round i) data b)
        round b js (WhirHonestQueries.opening w ctx round b data o.reply.queries.unique)) w =
      some o :=
  complete _ _ _ _ _ _ _ _ _ _ h (WhirHonestQueries.accepted _ _ _ _ _ _
    (sampled _ _ _ _ _ _ _ _ _ size pos h))

open WhirGroupSlots (Info Table Blocks Accepted)
open WhirCacheAgreement (Commitments)
open WhirOpeningRows (Flat)
open WhirHonestBase (opening maskRoot Committed)
open WhirProofProgram (prepare base)

def commitments (ctx : Digest) (info : Info) : Commitments :=
  ⟨ctx,fun i => if (info i).count.val = 1 ∧ (info i).slot.val = 0 then (info i).tree
    else block w (WhirMultiProof.bound ctx (info i)) 0 64⟩

theorem bindings (ctx : Digest) (info : Info) :
    WhirHonestPrepare.Roots w info (commitments w ctx info) := by
  intro i
  simp only [WhirGroupSlots.Matches,commitments]
  split <;> rfl

theorem first (e : Edge S R q 15 k d t g) (info : Info) (ctx : Digest)
    (tab : Table) (rows : Blocks) (mask : Flat) (groups : Accepted info tab)
    (bound : Committed w ctx tab rows info)
    (pos : 0 < t) (h : Prefix w 0 fuel q e s pre stage o) :
    let c := commitments w ctx info
    let op := opening w c.ctx tab rows mask o.reply.queries.unique
    answer (prepare info c op.paths.length) w = some tab ∧
    answer (roundProgram 0 fuel q e s pre stage fun js =>
      base info c (maskRoot w c.ctx mask) tab js op) w = some o := by
  let c := commitments w ctx info
  let js := o.reply.queries.unique
  let op := opening w ctx tab rows mask js
  have size := WhirHonestBase.count w ctx tab rows mask js
  have shape := sampled w 0 fuel q e s pre stage o (by decide) pos h
  exact ⟨(WhirHonestPrepare.prepared w info c op.paths.length tab).mpr
    ⟨groups,size,bindings w ctx info⟩,
    complete w 0 fuel q e s pre stage o (fun xs => base info c (maskRoot w ctx mask) tab xs op)
      h (WhirHonestBase.accepted w tab rows mask info c bound js shape)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRound
