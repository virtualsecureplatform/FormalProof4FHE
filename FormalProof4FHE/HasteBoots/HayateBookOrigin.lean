module
public import FormalProof4FHE.HasteBoots.HayateCommandOrigin
public import FormalProof4FHE.HasteBoots.HayateBookOrder
public import FormalProof4FHE.HasteBoots.HayateProfileHeader

@[expose] public section
/-!
# The identifier on a recovered page was supplied at initialization

A successful driver can leave a child active. All recorded parent
pages are still prefixes of the parked parent, whose first three
frames were fixed by the caller.
-/
namespace FormalProof4FHE.HasteBoots.HayateBookOrigin

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (new absorb)
open TranscriptFrame (Frame encodeMany encode_length)
open HayateProfileHeader (header)
open HayateProfileBytes (app fits distinct)
open HayateByteDomain (left)
open HayateHistory (Page read frames)
open HayatePayload (parent)
open HayateArchive (Book calls cache book ids capture)
open HayateFlow (Cursor)
open HayateCommandOrigin (root)
open HayateXofReader (run Verifier)
open HayateCommands (Driver verifier)
open HayateReference (finish)
open HayateCommandRun (begin)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

variable {n : ℕ} {S : Type} {p : Protocol16BlowupProfile} {d e : Digest}
    {db : Cache} {c : Cursor} {keys : List Input} {xs ys : List Frame} {b : Book n}

theorem encode (h : xs <+: ys) : encodeMany xs <+: encodeMany ys := by
  obtain ⟨tail,rfl⟩ := h
  refine ⟨encodeMany tail,?_⟩
  induction xs <;> simp_all only [encodeMany,List.nil_append,List.cons_append,List.append_assoc]

theorem initial : (new app d).input = encodeMany (HayateParent.header app d) := by
  simp only [new,absorb,HayateParent.header,encodeMany,List.nil_append,List.append_assoc,
    List.append_nil]

theorem unique {x : Input} (a : (new app d).input <+: x) (h : (new app e).input <+: x) :
    e = d := by
  have len : (new app e).input.length = (new app d).input.length := by
    simp only [new,absorb,List.length_append,encode_length,List.length_ofFn]
  have eq := (List.prefix_of_prefix_length_le h a len.le).eq_of_length len
  simp only [new,absorb,List.append_cancel_left_eq] at eq
  have hd := TranscriptFrame.encode_injective _ _
    ⟨by change (NativeTranscript.utf8 "trusted profile").length < _; decide +kernel,
      by simp only [List.length_ofFn]; decide +kernel⟩
    ⟨by change (NativeTranscript.utf8 "trusted profile").length < _; decide +kernel,
      by simp only [List.length_ofFn]; decide +kernel⟩ eq
  exact List.ofFn_injective (congrArg Frame.message hd)

theorem pages (v : HayateFlowState.Valid db keys c) :
    HayateParent.decoded (root c) ∧
    HayateParentOrder.Progress db keys (frames (root c)) := by
  obtain ⟨b,l,h,rfl,t⟩ := v.trace
  unfold root
  rw [← h]
  cases b with
  | root =>
    obtain ⟨_,u⟩ := t
    exact ⟨u.valid,u.order⟩
  | active =>
    obtain ⟨_,u,child⟩ := t
    obtain ⟨_,_,_,_,_,_,_,order,le,_⟩ := child.linked
    exact ⟨u.valid,order.more le⟩

def Started (b : Book n) (d : Digest) :=
  ∀ x ∈ (calls b).map (left n), ∀ z : Page, (read x).read (cache b) = some z →
    ∀ p e, header p e <+: parent z → e = d

theorem follows (v : HayateFlowState.Valid db keys c) (first : (new app d).input <+: root c)
    (x : Input) (mem : x ∈ keys) (z : Page) (ok : (read x).read db = some z)
    (h : header p e <+: parent z) : e = d := by
  obtain ⟨valid,order⟩ := pages v
  have base : HayateParent.header app e <+: header p e := List.prefix_append _ _
  have raw := encode (base.trans (h.trans (order.prior _ mem z ok)))
  rw [valid.exact,← initial] at raw
  exact unique first raw

theorem commanded (driver : Driver S) (w : World) (s : Digest × S) (t : ℕ)
    (verify : S → Prop) (pass : finish verify (run (verifier n driver) w (begin app s) t))
    (free : ¬ Collision (cache (book (verifier n driver) w (begin app s) t))) :
    Started (book (verifier n driver) w (begin app s) t) s.1 := by
  cases e : run (verifier n driver) w (begin app s) t with
  | none => simp [e,finish] at pass
  | some u =>
    rw [e] at pass
    cases u with
    | pending => exact False.elim pass
    | ready cursor state =>
      have start := HayateCommandOrigin.initial w n driver app fits distinct s t e
      have path : HayateFlow.Walk w (HayateCallList.asked
          (capture (verifier n driver)) w (begin app s,[]) t) cursor := by
        rw [HayateReference.asked]
        exact HayateCommandRun.valid n driver app fits distinct w s t e
      rw [HayateArchive.log] at free
      have v := HayateLedger.valid path free (HayateCallList.logged _ _ _ _)
      rw [Started,HayateArchive.log,HayateArchive.list,← HayateArchive.same,HayateCallList.names]
      intro x mem z ok p id h
      exact follows v start x mem z ok h

theorem at_page (origin : Started b d) {domain : 34 ≤ n} {off : ℕ} {bs : List Bool}
    {i : Fin bs.length} {z : Page} (lt : off+i.val < (calls b).length)
    (ok : (read (left n (ids b domain off bs i))).read (cache b) = some z)
    (h : header p e <+: parent z) : e = d := by
  apply origin _ _ _ ok _ _ h
  simp only [ids,HayateCalls.names,List.getElem?_eq_getElem lt,Option.getD_some]
  exact List.mem_map.mpr ⟨_,List.getElem_mem lt,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateBookOrigin
