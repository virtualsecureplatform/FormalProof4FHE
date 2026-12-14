module
public import FormalProof4FHE.HasteBoots.WhirMainConfigured
public import FormalProof4FHE.HasteBoots.WhirGatePlan

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainInitial
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGamma (completed chain firstTag secondTag)
open WhirGateLoop (Recorded receipt record truncate_at)
open WhirRowReplay (stride)
open WhirRowSearch (multiLabel)
open WhirSharedMachine (shared)
open WhirPriorScalars (Request Ready View stop)
open WhirTotalView (view)
open WhirStageReader (Spec Message lengthAt pre read)
open WhirVeilOffsets (tailEnd past suffix otpTag earlier)
open WhirStageWire (frame size ext decode decode_frame frame_length masked)
open WhirMultiProof (Quartic extValue)
open WhirMainStages (opening tailOf)
open WhirMainInner (Batch corrected initial)
open WhirFoldTransfer (layout)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
noncomputable section

variable {w : World} {log : List Observation} {p r fuel : ℕ} (pr : Digest)

theorem recovered {key : Input} {plan : Fin r → Request} {v : View r}
    (ok : Ready pr key plan w v) : view pr key plan w = v := by
  apply WhirBlockAccess.unique _ ok
  intro i
  have h := ok i
  unfold view
  split <;> rename_i le <;> simp only [le, ↓reduceIte] at h ⊢
  · split
    · exact Exists.choose_spec ‹_›
    · rename_i missed
      exact (missed ⟨_,h⟩).elim

theorem rows {a b key : Input} {xs : Fin r → K} {pos : ℕ}
    (run : chain pr multiLabel (shared w) log b r a xs)
    (sz : a.length = pos) (top : b <+: key) :
    a <+: key ∧ ∀ i, Recorded pr w log key multiLabel
      (pos + i.val * stride pr multiLabel) (xs i) := by
  induction r generalizing a pos with
  | zero =>
    rw [chain] at run
    exact ⟨run ▸ top,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [chain] at run
    obtain ⟨f,st,post,done,eq,obs,next⟩ := run
    have d : completed pr multiLabel a post (xs 0) (shared w) log := ⟨f,st,done,eq,obs⟩
    obtain ⟨len,sub⟩ := receipt d
    obtain ⟨sub',rest⟩ := ih next len
    refine ⟨sub.trans sub',?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using record d sz sub'
    | succ i =>
      simp only [Fin.val_succ,Nat.succ_mul,← sz]
      rw [show a.length + (i.val * stride pr multiLabel + stride pr multiLabel) =
        a.length + stride pr multiLabel + i.val * stride pr multiLabel by omega]
      exact rest i

variable (spec : Spec p r) (msg : Message spec)

def plan : Fin (r+2) → Request :=
  Fin.cons ⟨firstTag,tailEnd pr spec⟩ (Fin.cons
    ⟨secondTag,tailEnd pr spec + stride pr firstTag⟩
    (fun i : Fin r => ⟨multiLabel,lengthAt spec pr + i.val * stride pr multiLabel⟩))

def batch (key : Input) (v : View (r+2)) : Batch :=
  let d := read spec pr (key.take (lengthAt spec pr))
  let rhs := extValue (decode ext (key.take
    (lengthAt spec pr + r * stride pr multiLabel + size ext otpTag)))
  ⟨compress d.pkt.weights d.beta,d.alpha,
   unblind (d.init + mix (masked d) (fun i : Fin r => v i.succ.succ)) rhs,
   v 0,v (Fin.succ 0),tailOf (key.take (tailEnd pr spec))⟩

def block : WhirDynamicPlan.Block 19 1 :=
  ⟨r+2,plan pr spec,fun key v =>
    let b := batch pr spec key v
    (fun i j => corrected b (layout 19 1 (i,j)),initial b)⟩

theorem replay (run : WhirStageAudit.Draws pr fuel spec msg w log)
    {otp : Quartic} {tail : Fin 228 → Quartic}
    (bytes : msg.suffix = suffix otp tail) (rhs : msg.rhs = extValue otp) :
    batch pr spec msg.out.second.1 (view pr msg.out.second.1 (plan pr spec) w) =
      opening spec msg pr := by
  obtain ⟨_,_,chain',x,y⟩ := WhirStageExecution.receipts pr fuel _ _ _ _ _ run.1
  obtain ⟨len,tl,top⟩ := earlier pr spec msg run bytes
  have sz := (WhirStageReader.parsed spec msg (pr := pr) ⟨fuel,run.1⟩ run.2.1).1
  have sub : msg.out.fold.post <+: msg.out.second.1 :=
    List.IsPrefix.trans (show msg.out.fold.post <+: past spec msg from ⟨_,rfl⟩) top
  obtain ⟨early,reads⟩ := rows pr chain' sz sub
  have left := record x len (receipt y).2
  have right := record y ((receipt x).1.trans
    (congrArg (· + stride pr firstTag) len)) (List.prefix_refl _)
  let vals : View (r+2) := Fin.cons msg.out.first.2 (Fin.cons msg.out.second.2 msg.out.fold.xs)
  have ready : Ready pr msg.out.second.1 (plan pr spec) w vals := by
    intro i
    cases i using Fin.cases with
    | zero => exact WhirGatePlan.from_record pr left
    | succ i =>
      cases i using Fin.cases with
      | zero => exact WhirGatePlan.from_record pr right
      | succ i => exact WhirGatePlan.from_record pr (reads i)
  have middle : msg.out.fold.post ++ frame ext otpTag otp <+: msg.out.second.1 := by
    rw [past,bytes,suffix,← List.append_assoc] at top
    exact List.IsPrefix.trans ⟨_,rfl⟩ top
  have length := WhirVeilOffsets.length_chain pr chain'
  change msg.out.fold.post.length = (pre spec msg).length + _ at length
  have cut := truncate_at middle (by
    rw [List.length_append,length,sz,frame_length ext otpTag otp] :
    (msg.out.fold.post ++ frame ext otpTag otp).length =
      lengthAt spec pr + r * stride pr multiLabel + size ext otpTag)
  have decoded := congrArg (fun v : ext.Val => extValue v)
    (decode_frame ext otpTag msg.out.fold.post otp)
  change extValue (decode ext (msg.out.fold.post ++ frame ext otpTag otp)) = extValue otp at decoded
  rw [recovered pr ready,batch,truncate_at early sz,cut,decoded,
    truncate_at top len,← tl]
  unfold opening
  rw [rhs]
  rfl

/-- Install the reader using only the public stage description. -/
def install (a : WhirMainConfigured.Inputs) : WhirMainConfigured.Inputs :=
  { a with first := block pr spec }

theorem init (a : WhirMainConfigured.Inputs)
    (run : WhirStageAudit.Draws pr fuel spec msg w log)
    {otp : Quartic} {tail : Fin 228 → Quartic}
    (bytes : msg.suffix = suffix otp tail) (rhs : msg.rhs = extValue otp) :
    let data := (install pr spec a).first
    let v := opening spec msg pr
    data.init msg.out.second.1 (view pr msg.out.second.1 data.prior w) =
      (fun i j => corrected v (layout 19 1 (i,j)),initial v) := by
  exact congrArg (fun v : Batch =>
    (fun i j => corrected v (layout 19 1 (i,j)),initial v)) (replay pr spec msg run bytes rhs)

end
end FormalProof4FHE.HasteBoots.WhirMainInitial
