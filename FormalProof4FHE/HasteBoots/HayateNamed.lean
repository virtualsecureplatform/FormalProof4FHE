module
public import FormalProof4FHE.HasteBoots.HayateLabels
public import FormalProof4FHE.HasteBoots.HayateParcel
public import FormalProof4FHE.HasteBoots.HayateLogged

@[expose] public section
/-!
# Submitted labels and one log check for a role

An address resolves on the log to a delayed label. Its second
part fills in the words needed for the current prefix. Equality of
the observed outputs is required on all collision-free extensions
of the log. This also covers instructions recovered from an earlier
joint commitment. No witness or opening path is part of a label. All path and equation checks use the submitted data once.
-/
namespace FormalProof4FHE.HasteBoots.HayateNamed

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateLabels (Printer)
open HayateRebase (Update shift result)
open HayateCommitted (suffix matched response)
open HayateParcel (Parcel)
open HayateDatabase (Probe)
open HayateRequests (Reader)
open HayateExecution (bill)
open WhirCacheAgreement (Extends)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20500

variable {P X Y D V : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h} {u : Seen v} {fmt : Format d r bs}

structure Schema (cert : Certificate h) (u : Seen v) (fmt : Format d r bs) where
  put : Update cert
  label : Printer u fmt

variable (s : Schema cert u fmt) (t : Parcel fmt) (p : P)

/-- Only the current phase and the earlier tapes are reported. -/
def report (past : List Tape) : HayateInstructions.Label u.Data :=
  t.supply.map fun w => some (s.label.data (s.put.put (fmt.stage w) p) w past)

variable [DecidableEq D] (a : Reader D V u) (f : D → Tape) (z : V)

def named (old : Cache) := ∀ i : Fin (bill v).length, let x := a.name z i
  ∀ final, Extends old final → ¬ Collision final →
    (a.parse i (Reader.blank f x) x).read final =
      (report s t p ((a.raw f z).take i.val)).read final

def aligned (l : List Tape) :=
  let u := v p
  let x := u.play.run l
  let b := (u.received x).stage
  shift t.sent.stage b = t.sent.stage ∧ u.early.linked x.x b ∧ (u.late x.x x.out).linked x.y b

/-- The same local checks work after the common word is frozen.
The decoder does not query the candidate list. -/
def passes (t : Parcel fmt) (a : Role r d g j n bs X Y xs ys)
    (x : HayateRole.Result X Y j n) :=
  ∀ final, a.acceptsAt x (t.found final).stage

theorem pulled (a : Role r d g j n bs X Y xs ys) (x : HayateRole.Result X Y j n)
    (ok : HayateGrand.retry (a.registry x.x).data.tasks x.out.coins ∨
      (a.early.check x.x ∧ x.out.tree.ok ∧ t.located (a.received x) ∧
       (a.registry x.x).data.terminal (a.received x).values x.out ∧
       (a.late x.x x.out).check x.y ∧ x.opened)) :
    passes t a x := by
  intro final
  rcases ok with retry | ⟨first,tree,located,term,last,opened⟩
  · exact .inl retry
  exact .inr ⟨first,tree,.inl ⟨t.addresses _ located final,term⟩,last,opened⟩

theorem match_at (l : List Tape) (final : Cache) (hs : aligned (v := v) t p l) :
    matched (v (s.put.put (t.found final).stage p)) l (t.found final) := by
  refine HayateRebase.linked (s.put.keeps _ _) _ _ rfl ?_ hs.2.1 hs.2.2
  exact (congrArg (shift (t.found final).stage) hs.1).trans (t.batch final)

theorem presented {old final : Cache} (le : Extends old final) (free : ¬ Collision final)
    (ok : named s t p a f z old)
    (hs : aligned (v := v) t p (a.raw f z)) :
    a.displayed f z final (s.put.put (t.found final).stage p) := by
  intro i
  let l := a.raw f z
  let w := t.supply.read final
  let b := s.put.put (t.found final).stage p
  have hm := match_at s t p l final hs
  refine ⟨s.label.data b w (l.take i.val),?_,?_⟩
  · exact (ok i final le free).trans (by
      change some (s.label.data (s.put.put (fmt.stage w) p) w _) = _
      rw [show fmt.stage w = _ from t.filled final])
  exact s.label.shows b w l ((t.filled final).trans hm.1) _

variable (old : Cache) (claim : Claim k)

def checks :=
  let l := a.raw f z
  let x := v p
  let out := result x l True
  named s t p a f z old ∧ aligned (v := v) t p l ∧
    passes t x out ∧ t.sent.check.verify old (suffix x l) ∧
    ∃ pub, t.pins pub old ∧ cert.check pub p out.x claim

theorem admitted {final : Cache} (le : Extends old final) (free : ¬ Collision final)
    (ok : checks s t p a f z old claim) :
    HayateLogged.admitted a cert f z final (t.found final) claim := by
  obtain ⟨names,hs,pass,opened,pub,keys,layout⟩ := ok
  let l := a.raw f z
  let q := s.put.put (t.found final).stage p
  have eq := match_at s t p l final hs
  have e := s.put.keeps (t.found final).stage p
  have same : result (v p) l True = response (v q) l (t.found final) final := by
    rw [HayateRebase.earlier e]
    have yes : (t.found final).check.verify final (suffix (v q) l) :=
      t.paths le _ opened
    unfold result response
    rw [eq_true yes]
  refine ⟨q,presented s t p a f z le free names hs,?_,eq,?_⟩
  · change (v q).acceptsAt (response (v q) l (t.found final) final)
      ((v q).received ((v q).play.run l)).stage
    rw [← eq.1,← same]
    exact e.accepts _ (pass final)
  refine ⟨pub,?_,?_⟩
  · have pin := t.publicRows le free _ opened pub keys
    rw [eq.1] at pin
    exact pin
  rw [← same]
  exact s.put.maps _ _ _ _ _ layout

end
end FormalProof4FHE.HasteBoots.HayateNamed
