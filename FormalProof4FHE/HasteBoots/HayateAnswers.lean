module
public import FormalProof4FHE.HasteBoots.HayateIdentify

@[expose] public section
/-!
# Typed requests and exact replies at a checked address

The profile is carried through unchanged. The parsed input
determines the entire transcript preceding the getter. A successful
read fixes the typed program result and its consumed-byte receipt,
including candidates skipped in the middle of the answer.
-/
namespace FormalProof4FHE.HasteBoots.HayateAnswers

open InputIndexedOracle (Input World Byte bytes block)
open NativeTranscript (Transcript utf8 receipt finishField challengeBytes)
open TranscriptFrame (Frame encode encodeMany decodeAll lengthLimit)
open NativeFieldVector (State Status)
open NativeFieldAssembly (coefficients assemble)
open NativeUsizeMessage (Usize)
open HayateCollector (prime)
open HayateTypedInput (prepare pre last suffix query matchesDraw)
open HayateDrawPlan (Kind Draw base scalar index)
open HayateDrawSizes (Fits)
open HayateFieldRequest (address record status)
open HayateReply (Available)
open HayateProfiles (Tape)
open HayateGoldSix (basis)
open HayateByteDomain (D left)
open HayateArchive (book calls table flagged)
open HayateRetries (Early)
open OracleProgram (run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

def prior (profile : Fin 64 → Byte) (d : Draw) (x : Input) : Transcript :=
  let fs := (decodeAll x).getD []
  ⟨encodeMany (fs.take (fs.length - (suffix d).length)),profile⟩

variable (p : Fin 64 → Byte) {d : Draw} {x : Input}

theorem restore (h : matchesDraw d x) :
    query (prior p d x) d = x := by
  obtain ⟨fs,h⟩ := h
  rw [HayateTypedInput.encoded]
  simp only [prior,h,Option.getD_some,List.length_append,Nat.add_sub_cancel,List.take_left]
  exact (HayateTypedInput.appendMany _ _).symm.trans
    (TranscriptFrame.decodeAll_sound _ _ h).2.symm

theorem found (s : Transcript) (ok : HayateDomains.framed s)
    (fit : (utf8 d.label).length < lengthLimit) :
    prior s.profile d (query s d) = s := by
  obtain ⟨fs,h⟩ := HayateTypedInput.recognized s ok d fit
  have e := (TranscriptFrame.decodeAll_sound _ _ h).2
  rw [HayateTypedInput.encoded,HayateTypedInput.appendMany] at e
  simp only [prior,h,Option.getD_some,List.length_append,Nat.add_sub_cancel,List.take_left]
  rw [← List.append_inj_left' e rfl]

def finished (w : World) (s : Transcript) (a : Input) (n : ℕ) (u : Tape) (r : State) :=
  HayateStreamField.read w s a n = some r ∧
  (∀ fuel, 576 ≤ fuel → record w s a n fuel = record w s a n 576) ∧
  status w s a n = .finished r (finishField w r.phase).run.1 ∧
  r.phase.pending.input = address s a n ∧ r.phase.label = a ∧
  r.phase.consumed = bytes w (address s a n) 0 r.phase.consumed.length ∧
  r.phase.consumed.length ≤ 4608 ∧
  CanonicalTranscriptSampler.rustFieldReceipt w [] r.chunks = receipt w r.phase.consumed ∧
  ∃ len : r.values.length = n,
    HayateCoins.vector n u = coefficients prime n r.values len ∧
    ∀ i : Fin n, (HayateCoins.vector n u i).val =
      (BitVec.ofNat 64 (r.values[i.val]'(by omega))).toNat

variable (w : World) {u : Tape}

theorem completed {s : Transcript} {a : Input} {n : ℕ}
    (h : Available w (address s a n) u) (lim : n ≤ 548) :
    ∃ r, finished w s a n u r := by
  obtain ⟨r,result,eq,_⟩ := HayateReply.field _ _ _ _ h lim
  have ok : HayateTape.read n (HayateFieldRequest.tape w s a n) ≠ none := by
    have e : u = HayateFieldRequest.tape w s a n := h.block_eq
    rw [← e]
    exact fun no => h.enough (HayateStops.shortage lim no)
  obtain ⟨fuel,e⟩ := (HayateStreamField.complete _ _ _ _).mp result
  have done : status w s a n = .finished r (finishField w r.phase).run.1 := by
    rw [status,HayateRetries.equal _ _ _ _ e ok,e]
  have head := NativeFieldVector.header_preserved prime 576
    (NativeFieldVector.initial (HayateFieldRequest.phase s a n) n) w
  rw [← HayateFieldRequest.collected,← eq] at head
  obtain ⟨read,size,rec⟩ := HayateReply.receipt _ _ _ _ h lim result
  exact ⟨r,result,fun f hf => HayateFieldRequest.no_retry _ _ _ _ f hf ok,
    done,congrArg Transcript.input head.1,head.2,read,size,rec,
    HayateReply.words _ _ _ _ h lim result⟩

theorem vector (name : String) (n : Usize) (charge : Bool)
    (fit : n.val ≤ 548) (ok : matchesDraw (base name n.val charge) x) (seen : Available w x u) :
    let s := prior p (base name n.val charge) x
    ∃ r, finished w (NativePrimeRequest.prepare s .vector) (utf8 name) n.val u r ∧
      ∀ fuel, 576 ≤ fuel →
        (run (NativePrimeRequest.request prime fuel s .vector (utf8 name) n) w).run.1 =
          Status.finished r (finishField w r.phase).run.1 := by
  let s := prior p (base name n.val charge) x
  have h : Available w (address (NativePrimeRequest.prepare s .vector) (utf8 name) n.val) u :=
    Eq.mpr (congrArg (fun y => Available w y u) (restore p ok)) seen
  obtain ⟨r,t⟩ := completed w h fit
  refine ⟨r,t,fun f hf => ?_⟩
  exact (congrArg Prod.fst (t.2.1 f hf)).trans t.2.2.1

theorem extension (name : String) (charge : Bool)
    (ok : matchesDraw (scalar name charge) x) (seen : Available w x u) :
    let s := prior p (scalar name charge) x
    ∃ r, finished w (prepare s .extension) (utf8 name) (1*6) u r ∧
      (∀ fuel, 576 ≤ fuel →
        (run (TypedFieldRequest.extension prime 6 7 fuel s .scalar (utf8 name) 1) w).run.1 =
          Status.finished r (finishField w r.phase).run.1) ∧
      ∃ len : r.values.length = 1*6,
        HayateQuantumFold.scalar u = assemble basis 1 r.values len 0 ∧
        ∀ i : Fin 6, (basis.equivFun (HayateQuantumFold.scalar u) i).val =
          (BitVec.ofNat 64 (r.values[i.val]'(by omega))).toNat := by
  let s := prior p (scalar name charge) x
  have h : Available w (address (prepare s .extension) (utf8 name) (1*6)) u :=
    Eq.mpr (congrArg (fun y => Available w y u) (restore p ok)) seen
  obtain ⟨r,t⟩ := completed w h (by decide)
  refine ⟨r,t,fun f hf => ?_,HayateReply.sextic _ _ _ h t.1⟩
  exact (congrArg Prod.fst (t.2.1 f hf)).trans t.2.2.1

theorem positions {b k d t : ℕ} (r : HayateWhir.Round b k d t) (small : b < 64)
    (ok : matchesDraw (index t) x) (seen : Available w x r.query) :
    let s := prior p (index t) x
    let data := (challengeBytes w s (utf8 "WHIR coset queries v1") (t*8)).run.1.1
    let xs := HayateCosets.sample b t data
    xs = HayateFetch.draws r ∧ (WhirRankedQueries.ranked xs).unique = HayateFetch.indices r ∧
      ∀ i : Fin t, (WhirRankedQueries.ranked xs).unique[(WhirRankedQueries.ranked xs).rank i.val]? =
        some (r.index i).val := by
  apply HayateCosets.exact _ _ r small
  change r.query = block w (query (prior p (index t) x) (index t)) _ _
  rw [restore p ok,seen.block_eq]

end
end FormalProof4FHE.HasteBoots.HayateAnswers
