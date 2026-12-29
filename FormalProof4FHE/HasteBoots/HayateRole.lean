module
public import FormalProof4FHE.HasteBoots.HayateComponent

@[expose] public section
/-!
# One role with checks on both sides of the GKR transcript

The response from the GKR replay can determine later queries. The
candidate list is fixed before any component of this role. We retain
the public requirements on the weight maps and the base-field type of
the received words as explicit conditions for the reduction. The Rust
verifier does not receive extra certificates.
-/
namespace FormalProof4FHE.HasteBoots.HayateRole

open HayateBundles (Tuple)
open HayateCubic (Pool)
open HayateComponent (Component consistent)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateScript HayateChecks
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {X Y : Type} {r d g j n : ℕ} {bs xs ys : List Bool} {log : Log}

structure Role (r d g j n : ℕ) (bs : List Bool)
    (X Y : Type) (xs ys : List Bool) where
  pool : Pool (Tuple r)
  early : Component pool d bs X xs
  registry : X → Registry r d g j n
  late : X → Output j n → Component pool d bs Y ys
  view : ∀ (x : X) (out : Output j n), Y → Registry.View (registry x) bs out.tree.point
  same : ∀ x out y, (view x out y).stage.code.list (view x out y).stage.ys = pool.list

def calls (j n d : ℕ) (bs xs ys : List Bool) :=
  xs ++ (HayateGkr.calls j n ++ (ys ++ HayateStage.calls d bs))

structure Result (X Y : Type) (j n : ℕ) where
  x : X
  out : Output j n
  y : Y
  opened : Prop

/-- An alternative to pulling each slot through a specific registry.
Whenever the reached opening has a consistent candidate, the decoded
leaf equations provide its actual source evaluations. -/
def Certified (t : HayateStage.Stage d r bs) (jobs : HayateGkr.Data (Tuple r) j n)
    (out : Output j n) :=
  ∀ u ∈ t.code.list t.ys, consistent t u →
    ∃ vals : jobs.Values, jobs.terminal vals out ∧ jobs.authentic vals out u

namespace Role

variable (v : Role r d g j n bs X Y xs ys) (a : Result X Y j n)

def play : Script (Result X Y j n) (calls j n d bs xs ys) :=
  v.early.play.bind fun x =>
  ((v.registry x).data.play v.pool).bind fun out =>
  (v.late x out).play.bind fun y =>
  (v.view x out y).stage.verify.map fun ok => ⟨x,out,y,ok⟩

def received := v.view a.x a.out a.y

/-- The opening stage used here is the one reconstructed from
the final cache. Either the checked pull addresses work directly
or the sent terminal equations imply the same conclusion. -/
def acceptsAt (t : HayateStage.Stage d r bs) :=
  HayateGrand.retry (v.registry a.x).data.tasks a.out.coins ∨
    (v.early.check a.x ∧ a.out.tree.ok ∧
     (((v.received a).addresses t ∧ (v.registry a.x).data.terminal (v.received a).values a.out) ∨
       Certified t (v.registry a.x).data a.out) ∧
     (v.late a.x a.out).check a.y ∧ a.opened)

def accepts := v.acceptsAt a (v.received a).stage

def linked :=
  let stage := (v.received a).stage
  HayateBase.overBase stage.code stage.ys ∧
  v.early.linked a.x stage ∧ (v.late a.x a.out).linked a.y stage

def valid :=
  ∃ u ∈ v.pool.list,
    v.early.holds a.x u ∧ (v.registry a.x).data.valid u ∧
    (v.late a.x a.out).holds a.y u ∧ consistent (v.received a).stage u

theorem recover (safe : Safe log) (run : Runs log v.play a)
    (registered : v.linked a) (pass : v.accepts a) : v.valid a := by
  obtain ⟨x,hx,more⟩ := run.bind
  obtain ⟨out,hr,more⟩ := more.bind
  obtain ⟨y,hy,more⟩ := more.bind
  obtain ⟨ok,ho,rfl⟩ := more.map
  obtain ⟨clean,good⟩ := (v.registry x).data.recover v.pool safe hr
  obtain ⟨first,tree,eq,last,opened⟩ := pass.resolve_left clean
  obtain ⟨base,front,back⟩ := registered
  let t := v.view x out y
  obtain ⟨u,hu,claims⟩ := t.stage.recover safe ho opened
  have same : t.stage.code.list t.stage.ys = v.pool.list := v.same x out y
  obtain ⟨vals,term,auth⟩ : ∃ vals, (v.registry x).data.terminal vals out ∧
      (v.registry x).data.authentic vals out u := by
    rcases eq with ⟨located,term⟩ | certified
    · exact ⟨t.values,term,Registry.View.authentic out t located hu claims⟩
    exact certified u hu claims
  rw [same] at hu
  exact ⟨u,hu,v.early.recover safe hx first t.stage same base front u hu claims,
    good u hu vals tree term auth,
    (v.late x out).recover safe hy last t.stage same base back u hu claims,claims⟩

theorem safe_loss (safe : Safe log) (run : Runs log v.play a) :
    ¬ (v.accepts a ∧ v.linked a ∧ ¬ v.valid a) :=
  fun h => h.2.2 (v.recover a safe run h.2.1 h.1)

end Role

end
end FormalProof4FHE.HasteBoots.HayateRole
