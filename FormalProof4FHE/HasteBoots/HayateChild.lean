module
public import FormalProof4FHE.HasteBoots.HayateParent
import all Init.Data.String.Defs

@[expose] public section
/-!
# Recovering the active child and returning to the parent

The seed link is read from the fixed child header. The end of
the child contributes a single finish frame to the resumed
parent. Its preimage restores every local challenge address.
-/
namespace FormalProof4FHE.HasteBoots.HayateChild

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open NativeTranscript (utf8 Transcript absorb forkChild finishLinkedChild)
open NativeChildSeedView (HasHeader seededFrames)
open TranscriptFrame (Frame Valid encodeMany decodeAll littleEndian lengthLimit)
open HayateChildren (effective)
open HayateAncestry (seedInput finishInput)
open HayateHistory (frames isChild Event emit scan cost Recorded Page read localKeys)
open HayateChronology (Seen)
open HayateParent (Parent decoded)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

structure Child (old : Cache) (n : ℕ) (es : List Event) (keys here : List Input)
    (s parked : Transcript) : Prop where
  linked : ∃ p profile label ctx d,
    Parent old n es keys p ∧ old p.input = some d ∧
      HayateParentOrder.Progress old (keys ++ here) (frames p.input) ∧
      frames p.input <+: frames parked.input ∧ HasHeader s profile label ctx d
  addresses : localKeys s.input = here
  earlier : Seen old (keys ++ here)

variable {old : Cache} {n : ℕ} {es : List Event} {keys here : List Input}
    {s parked : Transcript} {k : Fin 9} {label value : Input}

theorem header {profile d : Digest} (h : HasHeader s profile label value d) :
    decoded s.input ∧ isChild s.input := by
  obtain ⟨xs,valid,bytes⟩ := h
  have dec := decoded.of ((TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨valid,bytes⟩)
  refine ⟨dec.1,?_⟩
  rw [isChild,dec.2]
  rfl

def seed (p : Transcript) (name ctx : Input) :=
  absorb (absorb p 6 name ctx) 2 (utf8 "classical child seed") (littleEndian 8 64)

theorem fork (world : World) (p : Parent old n es keys s)
    (a : label.length < lengthLimit) (b : value.length < lengthLimit)
    (logged : old (seedInput s label value) = some (block world (seedInput s label value) 0 64)) :
    let t := (forkChild world s label value).run.1
    Parent old n es keys t.1 ∧ Child old n es keys [] t.2 t.1 := by
  let d := block world (seedInput s label value) 0 64
  have front : Parent old n es keys (absorb s 6 label value) :=
    p.quiet ⟨a,b⟩ (by simp [effective]) (by decide)
  have ask : Parent old n es keys (seed s label value) :=
    front.quiet ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length]; decide⟩
      (by simp [effective,HayateSeeds.label]) (by decide)
  have answer : Valid ⟨3,utf8 "classical child seed",List.ofFn d⟩ :=
    ⟨by change (utf8 "classical child seed").length < lengthLimit; decide +kernel,
      by rw [List.length_ofFn]; decide⟩
  have le : frames (seed s label value).input <+:
      frames (absorb (seed s label value) 3 (utf8 "classical child seed") (List.ofFn d)).input := by
    rw [(HayateParent.next ask.valid answer).2]
    exact List.prefix_append _ _
  refine ⟨?_,⟨⟨_,s.profile,label,value,d,ask,logged,by simpa using ask.order,le,
    NativeChildSeedView.forkChild_header _ _ _ _ a b⟩,?_,by simpa using p.earlier⟩⟩
  · change Parent old n es keys (absorb (seed s label value) 3 (utf8 "classical child seed")
      (List.ofFn d))
    exact ask.quiet answer (by simp [effective]) (by decide)
  have valid := NativeChildSeedView.seededFrames_valid s.profile label value d a b
  have eq : (forkChild world s label value).run.1.2.input =
      encodeMany (seededFrames s.profile label value d) :=
    NativeChildSeedView.forkChild_input world s label value
  rw [localKeys,frames,eq,TranscriptFrame.decodeAll_encodeMany _ valid]
  rfl

variable (c : Child old n es keys here s parked) (fit : Valid ⟨k,label,value⟩)
include c fit

theorem Child.quiet (skip : effective ⟨k,label,value⟩ ≠ true) (kind : k ≠ 7) :
    Child old n es keys here (absorb s k label value) parked := by
  obtain ⟨p,profile,name,ctx,d,root,hit,order,le,h⟩ := c.linked
  refine ⟨⟨p,profile,name,ctx,d,root,hit,order,le,h.absorb _ _ _ fit⟩,?_,c.earlier⟩
  rw [localKeys,(HayateParent.next (header h).1 fit).2,HayateHistory.quiet _ _ skip kind]
  exact c.addresses

theorem Child.draw (free : ¬ Collision old) (bound : n ≤ 4)
    (yes : effective ⟨k,label,value⟩ = true) :
    let t := absorb s k label value
    Child old n es keys (here ++ [t.input]) t parked := by
  obtain ⟨p,profile,name,ctx,d,root,hit,order,le,h⟩ := c.linked
  let t := absorb s k label value
  have next := h.absorb _ _ _ fit
  have dec := HayateParent.next (header h).1 fit
  have address : localKeys t.input = here ++ [t.input] := by
    rw [localKeys,dec.2,HayateHistory.drawn _ _ yes,← dec.2,dec.1.exact,List.filterMap_append]
    rw [← c.addresses]; rfl
  have page := HayateHistory.child free (header next).2 next.quote hit root.done
    (root.count.trans_le bound)
  refine ⟨⟨p,profile,name,ctx,d,root,hit,?_,le,next⟩,address,?_⟩
  · rw [← List.append_assoc]
    exact order.snoc page
  rw [← List.append_assoc]
  apply c.earlier.snoc page
  change es.flatMap emit ++ localKeys t.input = (keys ++ here) ++ [t.input]
  rw [root.addresses,address,List.append_assoc]

omit fit in
theorem finish (world : World) (p : Parent old n es keys parked)
    (a : label.length < lengthLimit)
    (logged : old (finishInput s) = some (block world (finishInput s) 0 64)) :
    Parent old (n+1) (es ++ [.inr (finishInput s)]) (keys ++ here)
      (finishLinkedChild world parked s label).run.1.1 := by
  let x := finishInput s
  let d := block world x 0 64
  let t := absorb parked 7 label (List.ofFn d)
  have valid : Valid ⟨7,label,List.ofFn d⟩ := ⟨a,by rw [List.length_ofFn]; decide⟩
  have next := HayateParent.next p.valid valid
  have g := HayateParent.header_kept p valid
  have eq : scan (frames t.input) = scan (frames parked.input) ++ [.inr d] := by
    rw [next.2,HayateHistory.closed]
  have endKeys : localKeys x = here := by
    have quiet : Child old n es keys here
        (absorb s 2 (utf8 "classical child finish") (littleEndian 8 64)) parked :=
      c.quiet ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length]; decide⟩
        (by simp [effective]) (by decide)
    exact quiet.addresses
  change Parent old (n+1) (es ++ [.inr x]) (keys ++ here) t
  obtain ⟨_,_,_,_,_,_,_,order,le,_⟩ := c.linked
  have endPrefix : frames parked.input <+: frames t.input := by
    rw [next.2]
    exact List.prefix_append _ _
  refine ⟨next.1,g.1,g.2,?_,?_,?_,c.earlier,order.more (le.trans endPrefix)⟩
  · rw [eq]
    exact HayateHistory.record p.done (.found logged)
  · rw [eq,HayateHistory.add,p.count]; rfl
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    p.addresses,emit,endKeys]

end
end FormalProof4FHE.HasteBoots.HayateChild
