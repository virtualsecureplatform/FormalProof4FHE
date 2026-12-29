module
public import FormalProof4FHE.HasteBoots.HayatePackets

@[expose] public section
/-!
# A deterministic label for each request of a role

The first three phases report the view of the current message
and their local tape prefix. In the opening phase the submitted
packet supplies the representation. This construction needs no
choice of a witness or completed transcript to label a request.
-/
namespace FormalProof4FHE.HasteBoots.HayateLabels

open HayateProfiles (Tape)
open HayatePresentation (View)
open HayateGuide (Guide)
open HayateScript (Script)
open HayateRepresentable (taken serial mapped)
open HayateRole (Role Result)
open HayateRolePrefix (Seen Early Late linked)
open HayateStagePrefix (Format)
open HayateVisible (opening)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable {P A B X Y : Type} {bs cs xs ys : List Bool} {play : P → Script A bs}

structure Label (u : View play) (ok : P → List Tape → Prop) where
  data : P → List Tape → u.Data
  shows : ∀ p l, ok p l → ∀ i : ℕ, u.shows p (l.take i) (data p (l.take i))

def step (first : Guide play) (next : P → A → Script B cs)
    {v : View (fun z : P × A => next z.1 z.2)}
    {ok : P × A → List Tape → Prop} (after : Label v ok) :
    Label ((View.direct first).bind next v)
      (fun p l => ok (p,(play p).run l) (l.drop bs.length)) where
  data p past := if past.length < bs.length then .inl (past,first.view p past)
    else .inr (after.data (p,(play p).run past) (past.drop bs.length))
  shows p l h i := by
    by_cases early : (l.take i).length < bs.length
    · erw [ite_eq_left early]
      exact ⟨early,rfl⟩
    have enough : bs.length ≤ i := by rw [List.length_take] at early; omega
    erw [ite_eq_right early]
    refine ⟨le_of_not_gt early,?_⟩
    rw [taken _ _ _ enough,List.drop_take]
    exact after.shows _ _ h _

variable {r d g j n : ℕ} {v : P → Role r d g j n bs X Y xs ys} {u : Seen v}
    {fmt : Format d r bs}

structure Printer (u : Seen v) (fmt : Format d r bs) where
  data : P → fmt.Packet → List Tape → u.Data
  shows : ∀ p t l, fmt.stage t = ((v p).received ((v p).play.run l)).stage →
    ∀ i : ℕ, u.shows p (l.take i) (data p t (l.take i))

def printer (v : P → Role r d g j n bs X Y xs ys) (before : Early v) (after : Late v)
    (f : Format d r bs) (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    Printer (linked v before after (opening f) width height) f := by
  let lookup := (HayateGkrPrefix.guide width height).pull (fun z : P × X =>
    ((v z.1).pool,((v z.1).registry z.2).data))
  let stage := fun z : ((P × X) × HayateGkr.Output j n) × Y =>
    ((v z.1.1.1).view z.1.1.2 z.1.2 z.2).stage
  let tail := ((opening f).pull stage).map (B := Result X Y j n)
    (fun z pass => ⟨z.1.1.2,z.1.2,z.2,pass⟩)
  let last (t : f.Packet) : Label tail (fun z _ => f.stage t = stage z) :=
    ⟨fun _ past => (past,f.guide.view t past),fun _ _ h _ => ⟨t,h,rfl⟩⟩
  let back := fun z : (P × X) × HayateGkr.Output j n => fun y =>
    (stage (z,y)).verify.map (fun pass => (⟨z.1.2,z.2,y,pass⟩ : Result X Y j n))
  let middle := fun z : P × X => fun o =>
    ((v z.1).late z.2 o).play.bind (back (z,o))
  let front := fun p : P => fun x =>
    ((v p).registry x).data.play (v p).pool |>.bind (middle (p,x))
  let label := fun t => step before front (step lookup middle (step after back (last t)))
  refine ⟨fun p t l => (label t).data p l,?_⟩
  intro p t l h i
  apply (label t).shows
  unfold Role.received Role.play HayateRole.calls at h
  rw [serial,serial,serial,mapped] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateLabels
