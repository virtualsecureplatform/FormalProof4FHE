module
public import FormalProof4FHE.HasteBoots.HayateErasedComponents
public import FormalProof4FHE.HasteBoots.HayateReopen

@[expose] public section
/-!
# Interpreting a submitted role on the newly reconstructed words

Change the candidate list and the opening in every branch of a
backend. The registry, pulls, BatchFold requests and earlier
checks remain those of the submitted role. The reached branch
must carry the batch of the submitted packet. Its physical addresses
are compared in the new word, including any coalesced aliases.
-/
namespace FormalProof4FHE.HasteBoots.HayateRebase

open HayateProfiles (Tape)
open HayateNative (Backend)
open HayateStage (Stage)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateRole (Role Result)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRepresentable (serial mapped)
open HayateErasure (Same)
open HayateCommitted (Packet response suffix matched)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

variable {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool} (t : Stage d r bs)

def pool : Pool (Tuple r) := ⟨t.code.list t.ys,t.code.length t.ys⟩

def shift (s : Stage d r bs) := HayateReverify.replace s t.code t.ys t.opening

def backend {p : Pool (Tuple r)} {layout : HayateStack.Layout}
    (a : Backend r d g j n p bs X Y layout) : Backend r d g j n (pool t) bs X Y layout where
  registry := a.registry
  address := a.address
  view x o y :=
    let w := a.view x o y
    ⟨shift t w.stage,w.pull,w.weights⟩
  same _ _ _ := rfl

variable (a b : Role r d g j n bs X Y xs ys)

structure Keeps : Prop where
  early : Same a.early.play b.early.play
  registry : a.registry = b.registry
  late : ∀ x z, Same (a.late x z).play (b.late x z).play
  accepts : ∀ z, a.acceptsAt z t → b.acceptsAt z t
  stage : ∀ z, (b.received z).stage = shift t (a.received z).stage
  before : ∀ z s, a.early.linked z s → b.early.linked z (shift t s)
  after : ∀ x o z s, (a.late x o).linked z s → (b.late x o).linked z (shift t s)

variable {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} (c : Certificate h)

structure Update (c : Certificate h) where
  put : Stage d r bs → P → P
  keeps : ∀ t p, Keeps t (v p) (v (put t p))
  maps : ∀ t p pub x claim, c.check pub p x claim → c.check pub (put t p) x claim

def result (l : List Tape) (pass : Prop) : Result X Y j n :=
  { a.play.run l with opened := pass }

variable {a b t} (e : Keeps t a b)
include e

theorem lookup (x : X) :
    Same ((a.registry x).data.play a.pool) ((b.registry x).data.play b.pool) := by
  rw [e.registry]
  exact HayateErasure.gkr _ _ _

theorem earlier (l : List Tape) (pass : Prop) :
    result a l pass = result b l pass := by
  unfold result Role.play HayateRole.calls
  rw [serial,serial,serial,mapped,serial,serial,serial,mapped]
  dsimp only
  rw [e.early _,lookup e _ _,e.late _ _ _]

theorem move (l : List Tape) {z : Result X Y j n} (pass : Prop)
    (out : z = result a l pass) (ok : a.acceptsAt z t) :
    b.acceptsAt (result b l pass) t := by
  rw [← earlier e,← out]
  exact e.accepts z ok

theorem linked (l : List Tape) (u : Packet d r bs) (kt : t = u.stage)
    (same : shift t (a.received (a.play.run l)).stage = t)
    (first : a.early.linked (a.play.run l).x (a.received (a.play.run l)).stage)
    (last : (a.late (a.play.run l).x (a.play.run l).out).linked (a.play.run l).y
      (a.received (a.play.run l)).stage) :
    matched b l u := by
  have eq := earlier e l False
  have st := e.stage (result a l False)
  rw [eq] at st
  have ht : (b.received (b.play.run l)).stage = t := by
    change (b.received (result b l False)).stage = t
    rw [st,← eq]
    exact same
  have fr := e.before _ _ first
  have bk := e.after _ _ _ _ last
  rw [same] at fr bk
  unfold matched
  rw [← kt]
  refine ⟨ht.symm,congrArg Result.x eq ▸ fr,?_⟩
  change (b.late (result b l False).x (result b l False).out).linked
    (result b l False).y t
  rw [← eq]
  exact bk

end
end FormalProof4FHE.HasteBoots.HayateRebase
