module
public import FormalProof4FHE.HasteBoots.HayateJointEngineAddresses
public import FormalProof4FHE.HasteBoots.HayateJointNativeManifest

@[expose] public section
/-! A concrete decoder for the projected opening suffix.
Only the earlier circuit parser and fixed protocol geometry are supplied. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open Circuit Circuit.Replay
open HayateRepresentable (mapped serial)
open HayatePayload (Stream)
namespace Context
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {plan : HayateReadRows.Plan task.r} (c : Context plan) (b : c.Process)
    (v : Valid c.u c.pf) (d : c.Dimensions) (body : task.P)
    (raw : List HayateProfiles.Tape) (claim : Circuit.Statement k) (page : Stream)

open HayateHistory (Page)
open HayateProfiles (Tape)
open Joint.Early (Header Preview Display)
open ByteOracle (Outer outer)
open Manifest (config)
variable {L : ℕ} {a : Setup}

structure ReaderConfig (task : Spec i k goal) (a : Setup) (L : ℕ) where
  shape : Manifest.Config
  offset : ℕ
  pre : Fin task.schedule.length → Page → List HayateProfiles.Tape → Option (task.Panel a)
  prev : Fin task.schedule.length → (Outer L → HayateProfiles.Tape) → Outer L → K

variable (rc : ReaderConfig task a L)

def resize (n : ℕ) {m : ℕ} (pairs : Fin m → K × K) (j : Fin n) :=
  if lt : j.val < m then pairs ⟨j.val,lt⟩ else 0

def panel (task : Spec i k goal) (a : Setup) (p : HayateReadRows.Plan task.r)
    (past : List HayateProfiles.Tape) (e : Path.Details task.r (dim p)) : task.Panel a :=
  ⟨⟨p.count,Preview.full p.layout.commit⟩,fun y =>
    .inr (past,⟨e.1,y,e.2.1,resize (stage i).K.log2 e.2.2⟩)⟩

def parseLast (task : Spec i k goal) (a : Setup) (cfg : Manifest.Config)
    (page : Page) (past : List HayateProfiles.Tape) : Option (task.Panel a) := do
  let p ← Manifest.plan cfg task.r page
  let e ← Path.read p p.layout.ctx 1024 past.length page
  return panel task a p past e

def scanner : task.Scanner a (Outer L) where
  bytes := outer L
  offset := rc.offset
  parse j z l := if j.val < before task then rc.pre j z l else
    parseLast task a rc.shape z (l.drop (before task))
  prev := rc.prev

theorem resize_self (m n : ℕ) (eq : m = n) (pairs : Fin m → K × K) (v : Fin n → K × K)
    (he : ∀ j : Fin m, pairs j = v (j.cast eq)) : resize n pairs = v := by
  subst n
  funext j
  rw [resize,dite_eq_left j.isLt]
  exact he j

theorem viewed (depth : dim plan = (stage i).K.log2) (past : List HayateProfiles.Tape) :
    let e : Path.Details task.r (dim plan) :=
      ⟨(scenario v).size,HayateBatchPrefix.visible (batch v) past.length⟩
    (panel task a plan past e).showData = fun y =>
      .inr (past,⟨(scenario v).size,y,HayateBatchPrefix.visible
        (c.atDepth v (stage i).K.log2) past.length⟩) := by
  dsimp only [panel]
  have eq := resize_self _ _ depth
    (HayateBatchPrefix.visible (batch v) past.length).2
    (HayateBatchPrefix.visible (c.atDepth v (stage i).K.log2) past.length).2
    (fun _ => rfl)
  rw [eq]
  rfl

theorem later (a : Setup) (late : before task ≤ raw.length) :
    (fun y => task.render a ((c.paper b v d body).input y) raw) = fun y =>
      let past := raw.drop (before task)
      .inr (past,⟨(scenario v).size,y,HayateBatchPrefix.visible
        (c.atDepth v (stage i).K.log2) past.length⟩) := by
  funext y
  rw [Spec.render]
  dsimp only
  erw [ite_eq_right (Nat.not_lt.mpr late)]
  rfl

theorem parsed_last (ok : Fits c.u c.pf) (ready : Path.parentReady plan c.parent)
    (explicit : plan.layout.lift = true → c.u.explicit = true) (ctx : c.u.ctx = plan.layout.ctx)
    (depth : dim plan = (stage i).K.log2)
    (es : List HayateHistory.Event) (j : Fin (dim plan+2))
    (len : raw.length = (position task depth j).val) :
    ∃ t : task.Panel a,
      parseLast task a (config plan) (b.page es j) (raw.drop (before task)) = some t ∧
      Display t.header (Vectors.tables c.original c.pf) ∧
      t.showData = fun y => task.render a ((c.paper b v d body).input y) raw := by
  have size : (raw.drop (before task)).length = j.val := by
    rw [List.length_drop,len,position,Nat.add_sub_cancel_left]
  rw [parseLast,Manifest.read b es j v ok ready explicit ctx]
  simp only [Option.bind_eq_bind,Option.bind_some]
  have read := b.prefix_read es j v ok ready explicit (gates := 1024) v.terms
  rw [size,← ctx,read]
  refine ⟨_,rfl,Or.inl rfl,?_⟩
  rw [c.later b v d body raw a (by rw [len];exact Nat.le_add_right _ _)]
  have view := c.viewed (a := a) v depth (raw.drop (before task))
  rw [size] at view
  dsimp only
  rw [size]
  exact view

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
