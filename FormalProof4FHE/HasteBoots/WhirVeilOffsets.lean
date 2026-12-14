module
public import FormalProof4FHE.HasteBoots.WhirVeilFirst

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirVeilOffsets
open WhirVeilWire (blocks message count cap Proof points payload codec pair label)
open WhirMainStages (tailOf tailCodec tailTag opening)
open WhirStageWire (frame vec ext size frame_length)
open WhirStageReader (Spec Message pre lengthAt)
open WhirRowReplay (extension stride)
open WhirSharedSumcheck (gammaTag)
open WhirSharedMachine (shared history)
open WhirMultiProof (Quartic extValue)
open WhirVeilBatch (Verify tag)
open WhirAuxLinear (poly)
open WhirGoldFour (K)
open WhirPriorScalars (rate)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
noncomputable section

variable (pr : Digest) {p r : ℕ} (spec : Spec p r) (msg : Message spec)

def otpTag := utf8 "LiftWHIR VEIL ZK blinded y_eval_otp v1"
def suffix (otp : Quartic) (tail : Fin 228 → Quartic) :=
  frame ext otpTag otp ++ frame tailCodec tailTag tail

def tailEnd := lengthAt spec pr + r * stride pr WhirRowSearch.multiLabel +
  (size ext otpTag + size tailCodec tailTag)

theorem length_chain {w : World} {log : List Observation} {xs : Fin r → K} {a b : Input}
    (h : WhirGamma.chain pr WhirRowSearch.multiLabel w log b r a xs) :
    b.length = a.length + r * stride pr WhirRowSearch.multiLabel := by
  induction r generalizing a with
  | zero =>
    rw [WhirGamma.chain] at h
    simp [h]
  | succ n ih =>
    rw [WhirGamma.chain] at h
    obtain ⟨_,_,post,done,_,_,next⟩ := h
    rw [ih next,(extension pr _ done).1,Nat.succ_mul]
    omega

def past := msg.out.fold.post ++ msg.suffix

theorem earlier {w : World} {log : List Observation} {fuel : ℕ}
    (run : WhirStageAudit.Draws pr fuel spec msg w log)
    {otp : Quartic} {tail : Fin 228 → Quartic} (bytes : msg.suffix = suffix otp tail) :
    (past spec msg).length = tailEnd pr spec ∧
      (opening spec msg pr).tail = tailOf (past spec msg) ∧
      past spec msg <+: msg.out.second.1 := by
  obtain ⟨_,_,chain,x,y⟩ := WhirStageExecution.receipts pr fuel _ _ _ _ _ run.1
  obtain ⟨_,_,dx,_⟩ := x
  obtain ⟨_,_,dy,_⟩ := y
  refine ⟨?_,?_,?_⟩
  · have len := (WhirStageReader.parsed spec msg (pr := pr) ⟨fuel,run.1⟩ run.2.1).1
    change (msg.out.beta.1 ++ msg.middle).length = _ at len
    rw [past,List.length_append,length_chain pr chain,len,bytes,suffix,
      List.length_append,frame_length ext otpTag otp,frame_length tailCodec tailTag tail]
    rfl
  · change tailOf msg.suffix = _
    rw [past,bytes,suffix,← List.append_assoc,WhirMainStages.decoded,WhirMainStages.decoded]
  · exact (List.prefix_iff_eq_take.mpr (extension pr _ dx).2.symm).trans
      (List.prefix_iff_eq_take.mpr (extension pr _ dy).2.symm)

/-- The PoW nonce is encoded at variable width. Locate the queries
backwards from the end of the proof using a bounded set of frame sizes. -/
def width (m : Fin 213) := size
  (pair (vec ⟨m.val,m.isLt.trans (by decide)⟩ (fun _ => ext)) (vec 227 (fun _ => ext))) label

def back (m : Fin 213) (bytes : Input) :=
  WhirVeilWire.read (tailEnd pr spec) (bytes.length - width m - stride pr gammaTag) bytes

theorem parse (key shift : Input) (y : Proof key) (quot : Fin 227 → Quartic)
    (early : past spec msg <+: key) (tl : (past spec msg).length = tailEnd pr spec)
    (sl : (key ++ shift).length = key.length + stride pr gammaTag) :
    back pr spec ⟨count key,Nat.lt_succ_of_le (cap key)⟩ (key ++ shift ++ message key y quot) =
      payload key (tailOf (past spec msg)) y quot := by
  unfold back
  apply WhirVeilWire.parsed _ _ _ _ _ _ _ early tl
  rw [List.length_append,sl,message,frame_length (codec key) label (y,quot)]
  change key.length = key.length + stride pr gammaTag + size (codec key) label -
    size (codec key) label - stride pr gammaTag
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel]

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def Sound (w : World) :=
  ∀ (m : Message spec) (fuel : ℕ) (otp : Quartic) (tail : Fin 228 → Quartic)
    (key shift post : Input) (y : Proof key) (quot : Fin 227 → Quartic) (gamma z : K),
    WhirStageAudit.Draws pr fuel spec m w (history step q start w).2 →
    m.suffix = suffix otp tail → m.out.second.1 <+: key →
    WhirGamma.completed pr gammaTag key (key ++ shift) gamma (shared w) (history step q start w).2 →
    WhirGamma.completed pr tag (key ++ shift ++ message key y quot) post z
      (shared w) (history step q start w).2 →
    Verify (poly (opening spec m pr).tail) (poly (fun i => extValue (quot i))) (points key)
      (fun i => extValue (y i)) z →
    ∀ i, (poly (opening spec m pr).tail).eval (points key i) = extValue (y i)

def cost (q : ℕ) : ENNReal := 213 * rate q 438

theorem sound :
    ∃ e : Set World, law e ≤ cost q ∧ ∀ w ∉ e, Sound pr spec step start q w := by
  choose bad sz good using fun m : Fin 213 => WhirVeilBatch.sound pr step start q
    (r := 0) Fin.elim0 (fun pre _ => back pr spec m pre)
  refine ⟨⋃ m, bad m,?_,?_⟩
  · refine (measure_iUnion_le bad).trans ((ENNReal.tsum_le_tsum sz).trans ?_)
    simp [tsum_fintype,cost]
  intro w ne m fuel otp tail key shift post y quot gamma z draws bytes sub g done ok
  let i : Fin 213 := ⟨count key,Nat.lt_succ_of_le (cap key)⟩
  have h := good i w (fun x => ne (Set.mem_iUnion.mpr ⟨i,x⟩)) _ _ _ done
    Fin.elim0 (fun j => Fin.elim0 j)
  obtain ⟨tl,eq,early⟩ := earlier pr spec m draws bytes
  obtain ⟨_,_,gx,_⟩ := g
  rw [parse pr spec m key shift y quot (early.trans sub) tl (extension pr _ gx).1,← eq] at h
  exact h ok (WhirVeilWire.distinct key)

open WhirVeilFirst (Trace nextNode connects expected)
open WhirMainInner (Readers schedule node initial corrected)
open WhirVeilWire (response cell index)
open WhirOodBinding (Ticket)
open WhirMainFold (Connects)
open WhirProofRounds (Queries)
open WhirSharedSumcheck (State)
open WhirPriorScalars (View)
open WhirFoldTransfer (layout)
variable {g : ℕ} (grind : g = 17 ∨ g = 18) (cfg : Readers S R q) {w : World}

theorem first {fuel : ℕ} (sound : Sound pr spec step start q w)
    (draws : WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2)
    {otp : Quartic} {tail : Fin 228 → Quartic} (bytes : msg.suffix = suffix otp tail)
    (ticket : Ticket cfg.first.r 19 1)
    (word : ticket.word = fun i j => corrected (opening spec msg pr) (layout 19 1 (i,j)))
    {last : State K} {gamma : K} {tr : Transcript} {out : Queries}
    {shift : Input} {view : View cfg.first.r}
    (run : Trace step start (schedule pr grind cfg).first w ticket (initial (opening spec msg pr)) last gamma tr out shift view)
    (post : Input) (raw : Fin (blocks out.post.input).length → Fin 2 → K)
    (y : Proof out.post.input) (quot : Fin 227 → Quartic) (z : K)
    (auth : ∀ i j, raw i j = (opening spec msg pr).row.1 (cell out.post.input (index out.post.input i j)))
    (prior : msg.out.second.1 <+: tr.input)
    (done : WhirGamma.completed pr WhirVeilBatch.tag
      (out.post.input ++ shift ++ message out.post.input y quot) post z
      (shared w) (history step q start w).2)
    (ok : WhirVeilBatch.Verify (poly (opening spec msg pr).tail) (poly (fun i => extValue (quot i)))
      (points out.post.input) (fun i => extValue (y i)) z) :
    Connects step start q (schedule pr grind cfg).first w (node pr grind cfg (opening spec msg pr))
      (nextNode (schedule pr grind cfg).first w ticket last
        (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) gamma) := by
  have early := prior.trans (WhirShiftBytes.queries 19 106 run.drawOk).1
  have good := sound msg fuel otp tail _ shift post y quot gamma z draws bytes early run.done done ok
  have root : node pr grind cfg (opening spec msg pr) =
      ⟨(schedule pr grind cfg).first.src ticket.word,initial (opening spec msg pr)⟩ := by rw [word]; rfl
  rw [root]
  refine connects step start (schedule pr grind cfg).first w ticket run
    (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) ?_ (by decide)
  intro j mem
  have sampled := WhirVeilWire.sampled run.drawOk
  rw [run.seed] at sampled
  unfold expected
  rw [word]
  exact WhirVeilWire.agrees _ raw y _ ticket.alpha (opening spec msg pr) auth good j (by rw [sampled]; exact mem)


end
end FormalProof4FHE.HasteBoots.WhirVeilOffsets
