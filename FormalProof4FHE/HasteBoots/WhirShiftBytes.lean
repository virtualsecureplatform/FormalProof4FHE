module
public import FormalProof4FHE.HasteBoots.WhirTotalView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirShiftBytes
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Passed split returned sampled)
open WhirProofRounds (Message Reply Queries key afterPoint exchange draw drawn)
open WhirGateWire (ordinal scalar scalar_size readScalar read_scalar tailBytes payload)
open WhirOodBinding (pointTag)
open WhirJointQueries (afterNonce seedPhase positions)
open WhirPriorScalars (Request View Ready)
open WhirGoldFour (K)
open WhirSharedSumcheck (Shift State)
open WhirGateLoop (receipt record)
open WhirRowReplay (stride)
open WhirProofLoop (indexAt update)
open WhirCosetEvaluation (domain)
open WhirMultiProof (extValue)
noncomputable section

variable (pr : Digest) (round b t : ℕ)

def indices (xs : Input) :=
  NativeIndexRequest.ordered (2^b) t (tailBytes (t*8) xs)

theorem suffix (w : World) (tr : Transcript) (tag : Input) (n : ℕ) :
    let x := (challengeBytes w tr tag n).run.1
    tailBytes n x.2.input = x.1 := by
  let prior := absorb tr 2 tag (TranscriptFrame.littleEndian 8 n)
  let data := InputIndexedOracle.bytes w prior.input 0 n
  have len : data.length = n := List.length_ofFn
  change tailBytes n (prior.input ++ TranscriptFrame.encode ⟨3,tag,data⟩) = data
  have last (a : Input) : tailBytes n (a ++ data) = data := by
    rw [tailBytes,List.length_append,len,Nat.add_sub_cancel,List.drop_left]
  unfold TranscriptFrame.encode TranscriptFrame.sized
  rw [← List.append_assoc,← List.cons_append,← List.append_assoc]
  exact last _

variable {w : World} {log : List Observation} {g fuel : ℕ}

theorem queries {tr : Transcript} {nonce : WhirJointQueries.Nonce} {a : Queries}
    (ok : Passed w log (draw tr nonce g b t) a) :
    tr.input <+: a.post.input ∧ indices b t a.post.input = a.ordered := by
  obtain ⟨seed,_,_,order,eq⟩ := drawn ok
  rw [eq,order]
  constructor
  · have take : tr.input <+: a.seed.2.input := by
      rw [seed]
      exact WhirBlockAccess.bytes _ _ _ _
    have nonce : a.seed.2.input <+: (afterNonce a.seed nonce).input := List.prefix_append _ _
    exact take.trans (nonce.trans (WhirBlockAccess.bytes _ _ _ _))
  · unfold indices positions
    rw [suffix]

def endEval (pos : ℕ) :=
  pos + stride pr pointTag +
    (17 + (utf8 "WHIR ood eval v1").length + ((ordinal (round+1)).length + 33))

def evaluation (pos : ℕ) (xs : Input) :=
  extValue (readScalar (tailBytes 33 (xs.take (endEval pr round pos))))

theorem eval (pos : ℕ) (m : Message) {post xs : Input}
    (len : post.length = pos + stride pr pointTag)
    (sub : (afterPoint pr round m post).input <+: xs) :
    evaluation pr round pos xs = extValue m.ood := by
  have sz : (afterPoint pr round m post).input.length = endEval pr round pos := by
    simp only [afterPoint,appendBytes,absorb,List.length_append,
      TranscriptFrame.encode_length,scalar_size,len,endEval]
  have body := payload post (utf8 "WHIR ood eval v1") (ordinal (round+1)) (scalar m.ood)
  rw [scalar_size] at body
  rw [evaluation,← sz,← List.prefix_iff_eq_take.mp sub]
  change extValue (readScalar (tailBytes 33 (_ ++ TranscriptFrame.encode _))) = _
  rw [body,read_scalar]

variable {r : ℕ} (plan : Fin r → Request) (j : Fin r)
    {pre : Input} {m : Message} {reply : Reply}

theorem decoded (ok : Passed w log (exchange pr round fuel b t g m pre) reply)
    (slot : plan j = ⟨pointTag,(key round m pre).length⟩) {v : View r}
    (ready : Ready pr reply.queries.post.input plan w v) :
    v j = reply.z ∧ evaluation pr round (plan j).pos reply.queries.post.input = extValue m.ood ∧
    indices b t reply.queries.post.input = reply.queries.ordered := by
  obtain ⟨x,hx,rest⟩ := split ok
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨sub,order⟩ := queries b t ha
  have got := sampled pr fuel hx
  have lower : x.1 <+: (afterPoint pr round m x.1).input := List.prefix_append _ _
  have recd := record got rfl (lower.trans sub)
  rw [slot]
  refine ⟨?_,eval pr round _ m (receipt got).1 sub,order⟩
  have hit := ready j
  rw [slot] at hit
  have other := WhirGatePlan.from_record pr recd
  let req : Fin 1 → Request := fun _ => ⟨pointTag,(key round m pre).length⟩
  have eq := WhirBlockAccess.unique (pr := pr) (key := a.post.input) (requests := req)
    (u := w) (v := fun _ => v j) (z := fun _ => x.2) (fun _ => hit) (fun _ => other)
  exact congrFun eq 0

open WhirAlphaReader (scan)
open WhirProofLoop (execute advance Record post challenges Word)
open WhirPublicRounds (Poly values frame message decode)
open WhirOodBinding (Root Config)
open WhirAgreement (Cube reduce)
open WhirAlphaPlan (width size reads)
open WhirSharedSumcheck (alphaTag)
open WhirBlockAccess (Layout read)
open WhirTotalView (view ready prefix_view bad)

variable {n k d : ℕ} {whole : Input}

theorem completed (src : Root n) {h : ℕ} (msg : Fin h → Poly) (out : Record h)
    (f : Cube h → Fin (2^b) → K) (past : List K) (initial : Input) (s : State K)
    (ok : Passed w log (execute pr round fuel h msg past.length initial s.sigma) out)
    (top : post h out initial <+: whole) :
    (scan pr round src whole h initial.length (challenges out) f past s).current =
      advance h msg out s := by
  induction h generalizing initial s past with
  | zero => rfl
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured w ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    simp only [post,Fin.cons_zero,Fin.tail_cons] at top
    let point := initial ++ frame round past.length (msg 0)
    have len : point.length = initial.length + width round past.length := by
      unfold point
      rw [List.length_append,size]
    obtain ⟨sz,sub⟩ := receipt (sampled pr fuel hx)
    change x.1.length = point.length + stride pr alphaTag at sz
    have lower := (reads pr round fuel tail).1.trans top
    have inc : point <+: whole := sub.trans lower
    have le : initial.length + width round past.length + stride pr alphaTag ≤ whole.length :=
      by rw [← len,← sz]; exact lower.length_le
    have dec : message (whole.take (initial.length + width round past.length)) = values (msg 0) := by
      rw [← len,← List.prefix_iff_eq_take.mp inc]
      exact decode _ _ _ _
    have run : Passed w log (execute pr round fuel h (Fin.tail msg)
        (past ++ [x.2]).length x.1 (s.next (values (msg 0)) x.2).sigma) xs := by
      rw [List.length_append]
      exact tail
    rw [scan,ite_eq_left le,dec,← len,← sz,advance]
    simp only [Fin.cons_zero,Fin.tail_cons]
    exact ih _ _ (reduce f x.2) _ _ _ run top

variable (cfg : Config b k d t g) (a : Layout round cfg)
    {s : State K} {word : Word b k} {msg : Fin k → Poly} {out : Record k}

theorem state (ok : Passed w log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (top : post k out pre <+: whole) (good : w ∉ bad) (len : a.offset = pre.length)
    (init : a.init pre (view cfg.profile pre cfg.plan w) = (word,s)) :
    (read round cfg a whole (view cfg.profile whole cfg.plan w)).current = advance k msg out s := by
  have sub := (reads cfg.profile round fuel ok).1.trans top
  have proj : Ready cfg.profile whole (WhirAlphaPlan.plan cfg.profile round k 0 pre.length) w
      (fun i => view cfg.profile whole cfg.plan w (a.idx i)) := by
    intro i
    rw [← len,← a.slots i]
    exact ready _ _ _ _ good _
  have alpha := WhirBlockAccess.unique proj (WhirAlphaPlan.ready cfg.profile round fuel ok top)
  unfold WhirBlockAccess.read
  rw [len,← List.prefix_iff_eq_take.mp sub,prefix_view _ _ _ _ sub good,init,alpha]
  exact completed cfg.profile round b _ _ _ _ [] pre s ok top

def reconstruct (slot : Fin cfg.r) (xs : Input) (v : View cfg.r) (answer : Fin (2^b) → K) : Shift :=
  let loc := indexAt b t (indices b t xs)
  ⟨d,t+1,Fin.cons (v slot) (fun i => domain (cfg.w^(2^k)) b (loc i)),
    Fin.cons (evaluation cfg.profile round (cfg.plan slot).pos xs) (fun i => answer (loc i)),
    (read round cfg a xs v).current⟩

theorem reconstructed (slot : Fin cfg.r) (good : w ∉ bad)
    (len : a.offset = pre.length)
    (init : a.init pre (view cfg.profile pre cfg.plan w) = (word,s))
    (pos : cfg.plan slot = ⟨pointTag,(key round m (post k out pre)).length⟩)
    (ok : Passed w log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (ex : Passed w log (exchange cfg.profile round fuel b t g m (post k out pre)) reply)
    (answer response : Fin (2^b) → K)
    (matchesAt : ∀ i, answer (indexAt b t reply.queries.ordered i) =
      response (indexAt b t reply.queries.ordered i)) :
    reconstruct round b t cfg a slot reply.queries.post.input
      (view cfg.profile reply.queries.post.input cfg.plan w) answer =
      update cfg.w b k d t m reply response (advance k msg out s) := by
  have top := (List.prefix_append _ _).trans (WhirBlockAccess.point_prefix round fuel ex)
  have st := state round b t cfg a ok top good len init
  obtain ⟨point,ood,order⟩ := decoded cfg.profile round b t cfg.plan slot ex pos (ready _ _ _ _ good)
  simp only [reconstruct,update,point,ood,order,st,matchesAt]
end
end FormalProof4FHE.HasteBoots.WhirShiftBytes
