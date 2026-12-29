module
public import FormalProof4FHE.HasteBoots.HayateRustSegments
public import FormalProof4FHE.HasteBoots.HayateRustFrames
public import FormalProof4FHE.HasteBoots.HayateRustAccess
public import FormalProof4FHE.HasteBoots.HayateRustRequests

@[expose] public section
/-!
# The first two draws in a Rust tuple lookup

The receipt and typed preamble between these field requests have
no effective draw. Thus the previous-address decoder used by the
exception bound recovers the hash input exactly. This argument uses
only the prefix through the first reciprocal, even if Rust retries.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPairs

open InputIndexedOracle (World Input)
open NativeTranscript (Transcript utf8 finishField)
open TranscriptFrame (Frame Valid encodeMany decodeAll decodeAll_sound decodeAll_encodeMany)
open HayateTypedInput (prepare query pre last suffix)
open HayateByteDomain (D left)
open HayateRustAccess (page)
open HayateQuantumFold (scalar)
open HayateDrawPlan (Draw)
open HayateRetries (Early Break)
open HayateFramed (adjacent)
open HayateDomains (framed)
open HayateGoldSix (K)
open HayateLookup (Rows rejected)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

def first := HayateDrawPlan.scalar "extension tuple hash challenge"
def second := HayateDrawPlan.scalar "extension tuple reciprocal challenge"

variable {s : Transcript} {w : World} {r : NativeFieldVector.State}
    {x y : Input} {ds : List Input} {q m n : Nat} {a b : List Bool} {xs : List (D m)}

theorem consecutive (ok : framed s)
    (read : HayateStreamField.read w (prepare s .extension) (utf8 first.label) 6 = some r) :
    adjacent (query s first) (query (finishField w r.phase).run.1 second) := by
  have fit : (utf8 first.label).length < TranscriptFrame.lengthLimit := by decide +kernel
  obtain ⟨ps,issued⟩ := HayateTypedInput.recognized s ok first fit
  let f : Frame := ⟨5,utf8 first.label,(NativeTranscript.receipt w r.phase.consumed).run.1⟩
  let u := last (utf8 first.label) .extension
  let v := last (utf8 second.label) .extension
  let tail := [f] ++ pre .extension
  let head := (ps ++ pre .extension) ++ [u]
  have frame : decodeAll (query s first) = some head := by
    rw [issued]
    simp only [head,u,suffix,first,HayateDrawPlan.scalar,List.append_assoc]
  refine ⟨ps ++ pre .extension,tail,u,v,by decide +kernel,?_,frame,?_⟩
  · intro e he
    simp only [tail,pre,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> exact Bool.false_ne_true
  have init := decodeAll_sound _ _ frame
  have reply : (finishField w r.phase).run.1.input =
      query s first ++ TranscriptFrame.encode f := by
    rw [HayateRustFrames.received _ read]
    rfl
  rw [HayateTypedInput.encoded,reply,init.2]
  have extra : Valid f := ⟨fit,by dsimp only [f];rw [NativeTranscript.receipt_length];decide⟩
  have right : Valid v := HayateTypedInput.validLast _ (by decide +kernel) _
  have coded : encodeMany head ++ TranscriptFrame.encode f ++ encodeMany (suffix second) =
      encodeMany ((head ++ tail) ++ [v]) := by
    simp only [tail,suffix,second,HayateDrawPlan.scalar,v,HayateTypedInput.appendMany,
      TranscriptFrame.encodeMany,List.append_nil,List.append_assoc]
  rw [coded]
  apply decodeAll_encodeMany
  intro e he
  rcases List.mem_append.mp he with h|h
  · rcases List.mem_append.mp h with h|h
    · exact init.1 e h
    rcases List.mem_append.mp h with h|h
    · exact List.mem_singleton.mp h ▸ extra
    exact HayateTypedInput.validPre _ _ h
  exact List.mem_singleton.mp h ▸ right
/-- Exclude exceptions only in the charged prefix. The number of actual
    calls may be larger, for example after a failed reciprocal draw. -/
structure Safe (w : World) (q : Nat) (ds : List Input) : Prop where
  enough : ∀ {i x}, i < q → ds[i]? = some x → HayateReply.Available w x (page w x)
  regular : ∀ {i x y}, i+1 < q → ds[i]? = some x → ds[i+1]? = some y →
    adjacent x y → ¬ HayateStops.stop (scalar (page w x)) (page w y)

theorem of_marked (names : xs.map (left m) = ds)
    (budget : q ≤ a.length + b.length) (free : ¬ HayateRustSegments.Marked w a b xs) :
    Safe w q ds := by
  subst ds
  constructor
  · intro i x early h
    rw [List.getElem?_map] at h
    obtain ⟨d,atI,rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨rfl,?_⟩
    intro short
    apply free
    refine ⟨d,⟨i,early.trans_le budget,atI⟩,.inl ?_⟩
    rw [HayateRetries.actual]
    exact short
  intro i x y early u v pair stop
  rw [List.getElem?_map] at u v
  obtain ⟨c,atC,rfl⟩ := Option.map_eq_some_iff.mp u
  obtain ⟨d,atD,rfl⟩ := Option.map_eq_some_iff.mp v
  apply free
  refine ⟨d,⟨i+1,early.trans_le budget,atD⟩,.inr ⟨c,List.mem_of_getElem? atC,pair,?_⟩⟩
  rw [HayateRetries.actual,HayateRetries.actual]
  exact stop

theorem of_break (names : xs.map (left m) = ds)
    (budget : q ≤ a.length + b.length) (free : ¬ Break w a b xs) :
    Safe w q ds := by
  exact of_marked names budget (fun h => free h.fault)

theorem Safe.pair {i : Nat} {T : Rows K n m} (free : Safe w q ds)
    (early : i+1 < q) (u : ds[i]? = some x) (v : ds[i+1]? = some y)
    (link : adjacent x y) (cols : m ≤ 2) (small : ∀ i j, HayateStops.small (T i j)) :
    ¬ rejected T (scalar (page w x)) (scalar (page w y)) :=
  fun h => free.regular early u v link (HayateStops.reciprocal cols small h)

variable {l t : List Input}

theorem first_two (h : ds = l ++ [x,y] ++ t) :
    ds[l.length]? = some x ∧ ds[l.length+1]? = some y := by
  rw [h,List.append_assoc,List.getElem?_append_right (le_refl l.length),
    List.getElem?_append_right (Nat.le_succ l.length)]
  simp

theorem Safe.first_pair {T : Rows K n m} (free : Safe w q ds)
    (early : l.length+2 ≤ q) (shape : ds = l ++ [x,y] ++ t)
    (link : adjacent x y) (cols : m ≤ 2) (small : ∀ i j, HayateStops.small (T i j)) :
    HayateReply.Available w x (page w x) ∧ HayateReply.Available w y (page w y) ∧
    ¬ rejected T (scalar (page w x)) (scalar (page w y)) := by
  obtain ⟨u,v⟩ := first_two shape
  exact ⟨free.enough (by omega) u,free.enough (by omega) v,
    free.pair (by omega) u v link cols small⟩
end
end FormalProof4FHE.HasteBoots.HayateRustPairs
