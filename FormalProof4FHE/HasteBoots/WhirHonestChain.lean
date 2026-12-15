module
public import FormalProof4FHE.HasteBoots.WhirHonestStage

@[expose] public section
/-! Construct the three auxiliary stages from the same witness and
the actual previous replies. Each new root is fixed by its folded row. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestChain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroupSlots (Table)
open WhirBatchBridge (Data)
open WhirSharedPath (Instance initialState)
open WhirHonestSource (Rows)
open WhirHonestInitial (mixed)
open WhirHonestShift (claimed table)
open WhirHonestStage (Result generate)
open WhirOodBinding (Edge Auxiliary put)
open WhirProofLoop (Proof shift responseAt startResponse challenges)
open WhirContinuation (endInput)
open WhirJointQueries (Nonce)
open WhirMultiProof (ext)
noncomputable section

structure Setup where
  inst : Instance
  tab : Table
  data : Data
  a : Rows
  m : ℕ → K
  beta : K
  eta : K
  pre : Input
  fuel : ℕ

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (w : World) (c : Setup)
    (x : Result 2) (y z : Result 3)

def row0 := mixed c.a c.m c.eta
def row1 := claimed (row0 c) x.out
def row2 := claimed (row1 c x) y.out
def row3 := claimed (row2 c x y) z.out
def state0 := initialState c.inst c.data c.beta c.eta

def tree {b k d t : ℕ} (edge : Edge S R q b k d t g) (round : ℕ) (a : ℕ → K) :=
  WhirHonestTree.root w (fun i => ext c.inst.commitments.ctx round i) (table edge a) b

def path1 := WhirHonestFirst.path aux w c.inst c.tab c.a c.m x.out
def path2 := WhirHonestQueries.opening w c.inst.commitments.ctx 1 13
  (table aux.second (row1 c x)) y.out.reply.queries.unique
def path3 := WhirHonestQueries.opening w c.inst.commitments.ctx 2 12
  (table aux.third (row2 c x y)) z.out.reply.queries.unique

def state1 := (shift q aux.first (state0 c) x.stage x.out
  (startResponse q aux c.eta (path1 aux w c x) x.out)).next x.out.reply.gamma
def state2 := (shift q aux.second (state1 aux w c x) y.stage y.out
  (responseAt q aux.second y.out (path2 aux w c x y))).next y.out.reply.gamma
def state3 := (shift q aux.third (state2 aux w c x y) z.stage z.out
  (responseAt q aux.third z.out (path3 aux w c x y z))).next z.out.reply.gamma

def root3 (a : ℕ → K) := WhirHonestFinal.root w c.inst.commitments.ctx
  (WhirFinalCode.table aux.last.w a)

def first := generate aux.first w 0 c.fuel (state0 c) (row0 c) c.pre (tree w c aux.second 1)
def second := generate aux.second w 1 c.fuel (state1 aux w c x) (row1 c x)
  x.out.reply.post (tree w c aux.third 2)
def third := generate aux.third w 2 c.fuel (state2 aux w c x y) (row2 c x y)
  y.out.reply.post (root3 aux w c)
def last := WhirHonestExecute.generate w aux.last.profile 3 c.fuel 1
  (put (state3 aux w c x y z) (row3 c x y z)) 0 z.out.reply.post

variable (r : WhirHonestExecute.Result 1) (n : Nonce)

def proof : Proof :=
  ⟨x.stage,y.stage,z.stage,r.1,path1 aux w c x,path2 aux w c x y,path3 aux w c x y z,
    WhirFinalCode.proof aux.last.w (row3 c x y z) (challenges r.2) n w
      (endInput aux.last.profile z.out r.2) c.inst.commitments.ctx⟩

def Valid := WhirHonestDraw.Valid w (WhirProofRounds.commit
  (WhirFinalCode.message (row3 c x y z) (challenges r.2) n)
  (endInput aux.last.profile z.out r.2)) n g

structure Nonces where
  one : Nonce
  two : Nonce
  three : Nonce
  final : Nonce

open scoped Classical in
def build (ns : Nonces) : Option (Proof × WhirContinuation.Trace) :=
  (first aux w c ns.one).bind fun u =>
  (second aux w c u ns.two).bind fun v =>
  (third aux w c u v ns.three).bind fun l =>
  (last aux w c u v l).bind fun recs =>
  if Valid aux w c u v l recs ns.final then
    some (proof aux w c u v l recs ns.final,⟨u.out,v.out,l.out,recs.2⟩)
  else none

theorem size1 : (state1 aux w c x).size = 2^3 * 2^10 := by
  rw [state1,WhirHonestWeights.shifted]
  change (2:ℕ)^15 / 2^2 = _
  decide

theorem size2 : (state2 aux w c x y).size = 2^3 * 2^7 := by
  rw [state2,WhirHonestWeights.shifted,size1]
  decide

end
end FormalProof4FHE.HasteBoots.WhirHonestChain
