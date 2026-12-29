module
public import FormalProof4FHE.HasteBoots.HayateRustWhir
public import FormalProof4FHE.HasteBoots.HayateRustBatch

@[expose] public section
/-!
# Positions of scalar challenge loops on the actual verifier tape

A loop contributes alternating field and receipt reads. Every field
address belongs to the challenge domain, and every receipt is outside
that domain. Give each challenge its absolute position. When the full
draw count agrees, the existing global shortage event suffices for
all replies, including the last draw in each loop.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSegments

open HayateRustChannel
open InputIndexedOracle (Input World block)
open NativeTranscript (utf8 Transcript)
open HayateDomains (framed challenge)
open HayateTypedInput (typed marker basis)
open HayateCallList (effective)
open HayateProfiles (Tape)
open HayateReply (Available)
open HayateByteDomain (D left)
open HayateRetries (Break)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {A : Type} {w : World} {s t : Transcript} {r : Channel A}
    {i : ℕ} {ps : List A} {as : List HayateLeaves.Sextic} {xs : List Reader}

theorem framed_request (ok : framed s) (r : Channel A) (i : ℕ) (p : A) :
    framed (prompted s r i p) := by
  have offered := HayateDomains.append (name := utf8 r.post) (value := r.payload i p)
    ok r.title (r.valid _ _)
  have k : TranscriptFrame.Valid (typed false) :=
    HayateTypedInput.validPre .extension _ (List.mem_cons_self)
  have m : TranscriptFrame.Valid (marker true) :=
    HayateTypedInput.validPre .extension _ (.tail _ (.head _))
  have a := HayateDomains.append offered k.1 k.2
  have b := HayateDomains.append a m.1 m.2
  exact HayateDomains.append b HayateTypedInput.validBasis.1 HayateTypedInput.validBasis.2

theorem addresses (batch : Batch w r i s ps as t xs)
    (root : framed s) (distinct : utf8 r.alpha ≠ HayateFlow.identity) :
    effective (xs.flatMap reads) = xs.map Prod.fst := by
  induction batch with
  | nil => rfl
  | @cons j u _ _ _ _ p z read _ ih =>
    have typeOk := framed_request root r j p
    have tag : challenge (request u r j p) :=
      (HayateDomains.field typeOk r.label HayateCollector.prime 6).mpr distinct
    have no : ¬ challenge (HayateFlow.receipt z) := HayateDomains.receipt z.phase.consumed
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
    simp only [List.flatMap_cons,List.map_cons,effective,reads,List.filter_cons,
      tag,no,decide_true,decide_false,↓reduceIte,List.nil_append,List.cons_append]
    exact congrArg (List.cons _) tail

def Segment (whole : List Input) (xs : List Reader) :=
  ∃ before after, whole = before ++ xs.flatMap reads ++ after ∧
    effective whole = effective before ++ xs.map Prod.fst ++ effective after

variable {whole : List Input} {m : ℕ} {ds : List (D m)} {a b : List Bool}

theorem segment (batch : Batch w r i s ps as t xs)
    (root : framed s) (distinct : utf8 r.alpha ≠ HayateFlow.identity)
    {before after : List Input} (loc : whole = before ++ xs.flatMap reads ++ after) : Segment whole xs := by
  refine ⟨before,after,loc,?_⟩
  rw [loc,← addresses batch root distinct]
  simp only [effective,List.filter_append]

def raw (w : World) (xs : List Reader) (n : ℕ) : HayateSumcheck.Bytes n :=
  fun j => block w (((xs[j.val]?).map Prod.fst).getD []) 0 (576*8)

/-- A cancellation is visible to the checker only when both pages occur in
    the actual record. Only the index of the second page is charged. -/
def Marked (w : World) (a b : List Bool) (ds : List (D m)) :=
  ∃ x, HayateRetries.Early a b ds x ∧
    (HayateStops.short (HayateRetries.raw w x) ∨
      ∃ y ∈ ds, HayateFramed.adjacent (left m y) (left m x) ∧
        HayateStops.stop (HayateQuantumFold.scalar (HayateRetries.raw w y))
          (HayateRetries.raw w x))

theorem Marked.fault (h : Marked w a b ds) : Break w a b ds := by
  obtain ⟨x,atX,h⟩ := h
  refine ⟨x,atX,?_⟩
  rcases h with short | ⟨y,_,pair,stop⟩
  · exact .inl short
  rw [HayateByteReader.previous _ _ pair]
  exact stop

theorem Marked.charge {c d : List Bool} (h : Marked w a b ds)
    (bound : ds.length ≤ c.length + d.length) : Marked w c d ds := by
  obtain ⟨x,⟨i,_,atX⟩,bad⟩ := h
  exact ⟨x,⟨i,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atX).choose bound,atX⟩,bad⟩


theorem Segment.indices (seg : Segment whole xs)
    (names : ds.map (left m) = effective whole) :
    ∃ offset, offset + xs.length ≤ ds.length ∧
      ∀ j q, xs[j]? = some q → ∃ e, ds[offset+j]? = some e ∧ left m e = q.1 := by
  obtain ⟨l,r,_,h⟩ := seg
  rw [h] at names
  have len := congrArg List.length names
  simp only [List.length_map,List.length_append] at len
  refine ⟨(effective l).length,by omega,?_⟩
  intro j q atStep
  have lt : j < xs.length := List.getElem?_eq_some_iff.mp atStep |>.choose
  have eq := congrArg (fun as => as[(effective l).length+j]?) names
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_map,atStep,Option.map_some] at eq
  exact Option.map_eq_some_iff.mp eq

theorem Segment.available (seg : Segment whole xs)
    (names : ds.map (left m) = effective whole) (len : ds.length ≤ a.length+b.length)
    (safe : ¬ Marked w a b ds) (n : ℕ) (j : Fin n) (q : Reader) (atStep : xs[j.val]? = some q) :
    Available w q.1 (raw w xs n j) := by
  obtain ⟨offset,_,atIndex⟩ := seg.indices names
  obtain ⟨d,atD,addr⟩ := atIndex j.val _ atStep
  have lt : offset + j.val < ds.length := (List.getElem?_eq_some_iff.mp atD).choose
  have enough : ¬ HayateStops.short (HayateRetries.raw w d) :=
    fun h => safe ⟨_,⟨_,lt.trans_le len,atD⟩,.inl h⟩
  rw [HayateRetries.actual,addr] at enough
  simp only [raw,atStep,Option.map_some,Option.getD_some]
  exact ⟨rfl,enough⟩

theorem Segment.safe (seg : Segment whole xs)
    (names : ds.map (left m) = effective whole) (len : ds.length ≤ a.length+b.length)
    (safe : ¬ Break w a b ds) (n : ℕ) (j : Fin n) (q : Reader) (atStep : xs[j.val]? = some q) :
    Available w q.1 (raw w xs n j) := by
  exact seg.available names len (fun h => safe h.fault) n j q atStep

theorem whir (k : ℕ) :
    utf8 (HayateRustWhir.channel k).alpha ≠ HayateFlow.identity := by
  change utf8 HayateRustWhir.alpha ≠ _
  decide +kernel

theorem sparse :
    utf8 HayateRustBatch.channel.alpha ≠ HayateFlow.identity := by decide +kernel

end
end FormalProof4FHE.HasteBoots.HayateRustSegments
