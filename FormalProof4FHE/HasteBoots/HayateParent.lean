module
public import FormalProof4FHE.HasteBoots.HayateParentOrder
import all Init.Data.String.Defs

@[expose] public section
/-!
# Tracking the parent stream

A state records the effective requests, completed child streams
and the number of finishes to be expanded. Absorbing a response
does not add a request. A new request sees precisely the preceding
history followed by its own input.
-/
namespace FormalProof4FHE.HasteBoots.HayateParent

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (utf8 Transcript new absorb)
open TranscriptFrame (Frame Valid encode encodeMany decodeAll decodeAll_sound lengthLimit)
open HayateChildren (effective app)
open HayateHistory (frames isChild Event emit scan cost Recorded Page read)
open HayateChronology (Seen)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

def decoded (x : Input) := decodeAll x = some (frames x)

theorem decoded.of {x : Input} {xs : List Frame} (h : decodeAll x = some xs) :
    decoded x ∧ frames x = xs := by simp [decoded,frames,h]

theorem decoded.exact {x : Input} (h : decoded x) : encodeMany (frames x) = x :=
  (decodeAll_sound _ _ h).2.symm

variable {s : Transcript} {k : Fin 9} {label value : Input}
    {old : Cache} {n : ℕ} {es : List Event} {keys : List Input}

theorem next (h : decoded s.input) (fit : Valid ⟨k,label,value⟩) :
    let y := (absorb s k label value).input
    decoded y ∧ frames y = frames s.input ++ [⟨k,label,value⟩] := by
  apply decoded.of
  refine (TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with a | b
    · exact (decodeAll_sound _ _ h).1 _ a
    rw [List.mem_singleton.mp b]
    exact fit
  rw [HayateDomains.snoc,h.exact]
  rfl

structure Parent (old : Cache) (n : ℕ) (es : List Event) (keys : List Input)
    (s : Transcript) : Prop where
  valid : decoded s.input
  enough : 1 < (frames s.input).length
  root : ¬ isChild s.input
  done : Recorded old (scan (frames s.input)) es
  count : cost (scan (frames s.input)) = n
  addresses : es.flatMap emit = keys
  earlier : Seen old keys
  order : HayateParentOrder.Progress old keys (frames s.input)

def header (a : Input) (profile : Digest) : List Frame :=
  [⟨0,utf8 "protocol",utf8 "HasteBoots framed SHAKE256 v1"⟩,
   ⟨0,utf8 "application",a⟩,
   ⟨0,utf8 "trusted profile",List.ofFn profile⟩]

theorem initial (a : Input) (profile : Digest) (fits : a.length < lengthLimit) (main : a ≠ app) :
    Parent old 0 [] [] (new a profile) := by
  have eq : (new a profile).input = encodeMany (header a profile) := by
    simp only [new,absorb,header,encodeMany,List.nil_append,List.append_assoc,List.append_nil]
  have ok : decodeAll (new a profile).input = some (header a profile) := by
    refine (TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨?_,eq⟩
    intro t h
    simp only [header,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · unfold Valid; decide +kernel
    · exact ⟨by change (utf8 "application").length < lengthLimit; decide +kernel,fits⟩
    exact ⟨by change (utf8 "trusted profile").length < lengthLimit; decide +kernel,
      by rw [List.length_ofFn]; decide⟩
  obtain ⟨dec,fr⟩ := decoded.of ok
  refine ⟨dec,?_,?_,?_,?_,rfl,HayateChronology.empty,HayateParentOrder.empty⟩
  · rw [fr]; exact (by decide : 1 < 3)
  · rw [isChild,fr]
    exact fun e => main (Option.some.inj e)
  · rw [fr]; exact .nil
  rw [fr]; rfl

variable (p : Parent old n es keys s) (fit : Valid ⟨k,label,value⟩)
include p fit

theorem header_kept :
    let y := (absorb s k label value).input
    1 < (frames y).length ∧ ¬ isChild y := by
  dsimp only
  rw [isChild,(next p.valid fit).2,List.getElem?_append_left p.enough]
  exact ⟨by simpa using Nat.lt_succ_of_lt p.enough,p.root⟩

theorem Parent.quiet (skip : effective ⟨k,label,value⟩ ≠ true) (kind : k ≠ 7) :
    Parent old n es keys (absorb s k label value) := by
  have h := next p.valid fit
  have g := header_kept p fit
  refine ⟨h.1,g.1,g.2,?_,?_,p.addresses,p.earlier,p.order.more ?_⟩
  · rw [h.2,HayateHistory.quiet _ _ skip kind]
    exact p.done
  · rw [h.2,HayateHistory.quiet _ _ skip kind]
    exact p.count
  rw [h.2]
  exact List.prefix_append _ _

theorem Parent.draw (free : ¬ Collision old) (bound : n ≤ 4)
    (yes : effective ⟨k,label,value⟩ = true) :
    let t := absorb s k label value
    Parent old n (es ++ [.inl t.input]) (keys ++ [t.input]) t := by
  let t := absorb s k label value
  have h := next p.valid fit
  have g := header_kept p fit
  have eq : scan (frames t.input) = scan (frames s.input) ++ [.inl t.input] := by
    rw [h.2,HayateHistory.drawn _ _ yes,← h.2,h.1.exact]
  have done : Recorded old (scan (frames t.input)) (es ++ [.inl t.input]) := by
    rw [eq]
    exact HayateHistory.record p.done (.same _)
  have count : cost (scan (frames t.input)) = n := by
    rw [eq,HayateHistory.add,p.count]; rfl
  have address : (es ++ [(Sum.inl t.input : Event)]).flatMap emit = keys ++ [t.input] := by
    rw [List.flatMap_append,p.addresses]; rfl
  have page := HayateHistory.parent free g.2 done (count.trans_le bound)
  refine ⟨h.1,g.1,g.2,done,count,address,p.earlier.snoc page ?_,?_⟩
  · simp only [Page.keys,Option.map_none,Option.getD_none,List.append_nil,address]
    rfl
  have le : frames s.input <+: frames t.input := by
    rw [h.2]
    exact List.prefix_append _ _
  exact (p.order.more le).snoc page

end
end FormalProof4FHE.HasteBoots.HayateParent
