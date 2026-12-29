module
public import FormalProof4FHE.HasteBoots.HayateRepresentable

@[expose] public section
/-!
# Accepted native transcripts have typed annotations

Only the two opening stages encountered on this transcript must
come from the corresponding packet constructors. The other phases
supply their views directly. Erasing the annotations preserves the
original messages and every challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackets

open HayateProfiles (Tape)
open HayateKnowledge (History)
open HayateInteraction (Game)
open HayateInteractive (game)
open HayateRepresentable (serial mapped offered bind represented direct on_history)
open HayateAnnotations (verifier erase iff_erase)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRole (Role Result)
open HayateRolePrefix (Seen Early Late linked)
open HayateExecution (bill)
open HayateStagePrefix (Format)
open HayateVisible (opening)
open HayateTyped (schema)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000

variable {M P X Y P' X' Y' : Type} {k r d g j n r' d' g' j' n' : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}

def packet (f : Format d r bs) (x : Role r d g j n bs X Y xs ys) (z : Result X Y j n) :=
  ∃ p, f.stage p = (x.received z).stage

def covers (m : Seen v) (f : Format d r bs) :=
  ∀ p raw, (bill v).length ≤ raw.length →
    packet f (v p) ((v p).play.run raw) → offered m p raw

theorem linked_covers (before : Early v) (after : Late v) (f : Format d r bs)
    (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    covers (linked v before after (opening f) width height) f := by
  intro p raw full found
  simp only [bill,HayateRole.calls,List.length_append] at full
  unfold packet Role.received Role.play HayateRole.calls at found
  rw [serial,serial,serial,mapped] at found
  unfold linked
  refine bind _ _ _ _ _ ?_ (direct _ _ _) ?_
  · simpa only [List.length_append] using full
  refine bind _ _ _ _ _ ?_ (direct _ _ _) ?_
  · simp only [List.length_append,List.length_drop]
    omega
  refine bind _ _ _ _ _ ?_ (direct _ _ _) ?_
  · simp only [List.length_append,List.length_drop]
    omega
  exact represented (play := fun s : HayateStage.Stage d r bs => s.verify)
      f.stage f.guide _ _ found

variable {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (a : Claim k → History M → P) (b : Claim k → History M → P')
    (left : Certificate main) (right : Certificate key)
    (m : Seen v) (s : Seen w) (c : Claim k) (h : History M)

def result : Result X Y j n × Result X' Y' j' n' :=
  ((game a b left right).program c h).run (Game.answers h)

theorem annotatable {f : Format d r bs} {f' : Format d' r' bs'}
    (hm : covers m f) (hs : covers s f') (size : h.length = (bill v ++ bill w).length)
    (first : packet f (v (a c h)) (result a b left right c h).1)
    (last : packet f' (w (b c h)) (result a b left right c h).2) :
    HayateAnnotations.representable (game a b left right) (schema a b left right m s) c h := by
  have total : (bill v ++ bill w).length ≤ (Game.answers h).length := by
    simpa only [Game.answers,List.length_map] using size.ge
  have one : (bill v).length ≤ (Game.answers h).length :=
    le_trans (by rw [List.length_append]; omega) total
  have two : (bill w).length ≤ ((Game.answers h).drop (bill v).length).length := by
    rw [List.length_drop]
    rw [List.length_append] at total
    omega
  simp only [result,game,serial,mapped] at first last
  apply on_history _ _ _ _ size
  unfold schema
  refine bind _ _ _ _ _ total ?_ ?_
  · exact hm (a c h) _ one first
  exact hs (b c h) _ two last

theorem accepts {f : Format d r bs} {f' : Format d' r' bs'}
    (hm : covers m f) (hs : covers s f') (size : h.length = (bill v ++ bill w).length)
    (first : packet f (v (a c h)) (result a b left right c h).1)
    (last : packet f' (w (b c h)) (result a b left right c h).2) :
    (∃ t, erase _ (schema a b left right m s) t = h ∧
      (verifier _ (schema a b left right m s)).complete c t) ↔
    (game a b left right).complete c h := by
  rw [iff_erase]
  exact and_iff_left (annotatable a b left right m s c h hm hs size first last)

end
end FormalProof4FHE.HasteBoots.HayatePackets
