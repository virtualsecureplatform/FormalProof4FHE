module
public import FormalProof4FHE.HasteBoots.HayateRustSegments
public import FormalProof4FHE.HasteBoots.HayateRustLayout
public import FormalProof4FHE.HasteBoots.HayateScheduleCheck

@[expose] public section
/-!
# Intervals of typed challenge addresses

An interval is described by the exact addresses newly appended to the
effective reader trace. Its entries are checked against the public draw
plan, including the field preamble and the encoded length.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRequests

open InputIndexedOracle (Input World)
open HayateDrawPlan (Draw Kind scalar base index queries)
open HayateTypedInput (query matchesDraw recognized)
open HayateDomains (framed challenge)
open HayateCallList (effective)
open NativeTranscript (Transcript utf8)
open HayateRustChannel (Channel offered Batch Reader prompted request closed draw)
open HayateRustSegments (framed_request)
open HayateRustLayout (Profile params)
open WhirClassicalRounds (draws)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 21500

def Interval (x y : List Input) (ds : List Draw) :=
  ∃ xs, effective y = effective x ++ xs ∧ List.Forall₂ matchesDraw ds xs

variable {x y z : List Input} {ds es : List Draw} {w : World} {s t : Transcript}
    {xs : List Reader} {A : Type} {r : Channel A} {i : Nat} {ps : List A}
    {as : List HayateLeaves.Sextic}

theorem empty (eq : effective y = effective x) : Interval x y [] :=
  ⟨[],by rwa [List.append_nil],.nil⟩

theorem single (s : Transcript) (d : Draw) (ok : framed s)
    (fit : (utf8 d.label).length < TranscriptFrame.lengthLimit)
    (h : effective y = effective x ++ [query s d]) : Interval x y [d] :=
  ⟨_,h,.cons (recognized s ok d fit) .nil⟩

theorem merge {xs ys : List Input}
    (a : List.Forall₂ matchesDraw ds xs) (b : List.Forall₂ matchesDraw es ys) :
    List.Forall₂ matchesDraw (ds ++ es) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one ih

theorem Interval.join (a : Interval x y ds) (b : Interval y z es) :
    Interval x z (ds ++ es) := by
  obtain ⟨xs,h,f⟩ := a
  obtain ⟨ys,g,t⟩ := b
  exact ⟨xs ++ ys,by rw [g,h,List.append_assoc],merge f t⟩

theorem Interval.all (a : Interval x y ds) (first : effective x = []) :
    List.Forall₂ matchesDraw ds (effective y) := by
  obtain ⟨xs,h,ok⟩ := a
  rwa [h,first,List.nil_append]

theorem Interval.split (a : Interval x y ds)
    {xs : List Input} (e : effective y = effective x ++ xs) :
    List.Forall₂ matchesDraw ds xs := by
  obtain ⟨ys,h,ok⟩ := a
  exact List.append_cancel_left (h.symm.trans e) ▸ ok

theorem Interval.length (a : Interval x y ds) :
    (effective y).length = (effective x).length + ds.length := by
  obtain ⟨xs,h,f⟩ := a
  rw [h,List.length_append,f.length_eq]

theorem loop (batch : Batch w r i s ps as t xs)
    (root : framed s) (distinct : utf8 r.alpha ≠ HayateFlow.identity) :
    List.Forall₂ matchesDraw (List.replicate ps.length (draw r)) (xs.map Prod.fst) := by
  induction batch with
  | nil => exact .nil
  | @cons j u _ _ _ _ p z read _ ih =>
    have typeOk := framed_request root r j p
    have tag : challenge (request u r j p) :=
      (HayateDomains.field typeOk r.label HayateCollector.prime 6).mpr distinct
    obtain ⟨ys,init⟩ := root.2
    have ready := closed init read
    have head : (NativeTranscript.finishField w z.phase).run.1.input.head? = some 0 := by
      change (z.phase.pending.input ++ _).head? = _
      rw [List.head?_append]
      have pending : z.phase.pending.input = request u r j p :=
        congrArg NativeTranscript.Transcript.input (HayateFlow.header
          (c := ⟨prompted u r j p,none,0,0⟩) read).1
      rw [pending,tag.1]
      rfl
    have tail := ih ⟨head,_,ready⟩
    rw [List.length_cons,List.replicate_succ,List.map_cons]
    exact .cons (recognized (offered u r j p)
      (HayateDomains.append root r.title (r.valid j p)) (draw r) r.label) tail

theorem numbers (prof : Profile) :
    let a := params prof true
    let b := params prof false
    let q := queries prof
    [draws a 0,draws a 1,draws a 2,draws a 3] = [q.first,q.first,q.third,q.fourth] ∧
    [draws b 0,draws b 1,draws b 2] = [q.first,q.first,q.third] := by
  cases prof <;> decide +kernel

end
end FormalProof4FHE.HasteBoots.HayateRustRequests
