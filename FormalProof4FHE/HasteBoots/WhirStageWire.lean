module
public import FormalProof4FHE.HasteBoots.WhirStageTrial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageWire
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open WhirMultiProof (Raw Quartic raw raw_len extValue baseValue)
open WhirGateWire (scalar scalar_size readScalar read_scalar tailBytes)
open WhirStageRows (Record Stage Query Claim Packet)
open WhirGoldFour (K)
open WhirLiftPhysical (tag)
open WhirSharedMachine (shared history)
open WhirDeltaParent (Parent)
open WhirStageTrial (Decode Assemble)
open scoped Classical
noncomputable section

/-- A fixed public shape gives a fixed payload length, even when adjacent
vectors have different sizes and different varint header widths. -/
structure Codec where
  Val : Type
  zero : Val
  write : Val → Input
  fixed : ∀ x y, (write x).length = (write y).length
  read : Input → Val
  roundtrip : Function.LeftInverse read write

theorem Codec.inj (c : Codec) : Function.Injective c.write := c.roundtrip.injective

def base : Codec := ⟨Raw,0,raw,fun x y => (raw_len x).trans (raw_len y).symm,
  WhirGateWire.readRaw,WhirGateWire.read_raw⟩
def ext : Codec := ⟨Quartic,0,scalar,fun x y => (scalar_size x).trans (scalar_size y).symm,
  readScalar,read_scalar⟩

variable {n : ℕ}

def concat (c : Fin n → Codec) (x : ∀ i, (c i).Val) :=
  (List.ofFn fun i => (c i).write (x i)).flatten

theorem length (c : Fin n → Codec) (x y : ∀ i, (c i).Val) :
    (concat c x).length = (concat c y).length := by
  induction n with
  | zero => simp [concat]
  | succ n ih =>
    simp only [concat,List.ofFn_succ,List.flatten_cons,List.length_append]
    exact congrArg₂ Nat.add ((c 0).fixed _ _) (ih (fun i => c i.succ)
      (fun i => x i.succ) (fun i => y i.succ))

theorem injective (c : Fin n → Codec) : Function.Injective (concat c) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro x y eq
    simp only [concat,List.ofFn_succ,List.flatten_cons] at eq
    obtain ⟨hd,tl⟩ := List.append_inj eq ((c 0).fixed _ _)
    have same := ih (fun i => c i.succ) (a₁ := fun i => x i.succ) (a₂ := fun i => y i.succ) tl
    funext i
    cases i using Fin.cases with
    | zero => exact (c 0).inj hd
    | succ i => exact congrFun same i

/-- Split according to the public child widths. Later children can have
different widths, including different vector length headers. -/
def codecWidth (c : Codec) := (c.write c.zero).length

def readConcat (c : Fin n → Codec) (xs : Input) (i : Fin n) : (c i).Val :=
  let offset := ((List.ofFn fun j => codecWidth (c j)).take i.val).sum
  (c i).read ((xs.drop offset).take (codecWidth (c i)))

theorem read_concat (c : Fin n → Codec) (x : ∀ i, (c i).Val) :
    readConcat c (concat c x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    have len : codecWidth (c 0) = ((c 0).write (x 0)).length := (c 0).fixed _ _
    cases i using Fin.cases with
    | zero =>
      simp only [readConcat,concat,List.ofFn_succ,List.flatten_cons,Fin.val_zero,
        List.take_zero,List.sum_nil,List.drop_zero,len,List.take_left,(c 0).roundtrip (x 0)]
    | succ i =>
      simp only [readConcat,concat,List.ofFn_succ,List.flatten_cons,Fin.val_succ,
        List.take_succ_cons,List.sum_cons,len,← List.drop_drop,List.drop_left]
      exact congrFun (ih (fun j => c j.succ) (fun j => x j.succ)) i

def vec (n : Usize) (c : Fin n.val → Codec) : Codec where
  Val := ∀ i, (c i).Val
  zero i := (c i).zero
  write x := NativeUsizeMessage.encode n ++ concat c x
  fixed x y := by simp only [List.length_append,length c x y]
  read xs := readConcat c (xs.drop (NativeUsizeMessage.encode n).length)
  roundtrip x := by simp only [List.drop_left,read_concat]

variable (c : Codec) (label : Input)

def frame (v : c.Val) := TranscriptFrame.encode ⟨1,label,c.write v⟩
def size := (frame c label c.zero).length

theorem frame_length (v : c.Val) : (frame c label v).length = size c label := by
  simp only [frame,size,TranscriptFrame.encode_length,c.fixed v c.zero]

/-- Check every header and exact payload length against the canonical
writer, even for empty vectors. -/
def parsePayload (xs : Input) : Option c.Val :=
  let v := c.read xs
  if c.write v = xs then some v else none

theorem parsePayload_iff (xs : Input) (v : c.Val) :
    parsePayload c xs = some v ↔ xs = c.write v := by
  constructor
  · intro h
    simp only [parsePayload] at h
    split at h
    · rename_i eq
      exact eq.symm.trans (congrArg c.write (Option.some.inj h))
    · contradiction
  · rintro rfl
    simp only [parsePayload,c.roundtrip v,ite_true]

def decode (xs : Input) : c.Val :=
  (parsePayload c (tailBytes (c.write c.zero).length xs)).getD c.zero

theorem decode_frame (pre : Input) (v : c.Val) :
    decode c (pre ++ frame c label v) = v := by
  have part := WhirGateWire.payload pre label [] (c.write v)
  rw [List.nil_append,c.fixed v c.zero] at part
  rw [decode,frame,part,(parsePayload_iff c _ v).mpr rfl]
  rfl

/-- Validate a complete frame, including the operation, label and both
length fields. The replay reader above only needs its payload suffix. -/
def parseFrame (xs : Input) : Option c.Val :=
  let v := decode c xs
  if frame c label v = xs then some v else none

theorem parseFrame_iff (xs : Input) (v : c.Val) :
    parseFrame c label xs = some v ↔ xs = frame c label v := by
  constructor
  · intro h
    simp only [parseFrame] at h
    split at h
    · rename_i eq
      exact eq.symm.trans (congrArg (frame c label) (Option.some.inj h))
    · contradiction
  · rintro rfl
    have e : decode c (frame c label v) = v := decode_frame c label [] v
    simp only [parseFrame,e,ite_true]

def rowTag := utf8 "LiftWHIR deferred row evals v1"
def crossTag := utf8 "LiftWHIR deferred cross evals v1"

structure Shape where
  stages : Usize
  tables : Fin stages.val → Usize
  queries : Fin stages.val → Usize
  cells : ∀ i, Fin (tables i).val → Usize
  missing : Usize
  counts : Fin missing.val → Usize

variable (sh : Shape)
def rows := vec sh.stages fun i => vec (sh.tables i) fun j =>
  vec (sh.queries i) fun _ => vec (sh.cells i j) fun _ => base

def crosses := vec sh.missing fun i => vec (sh.counts i) fun _ => ext
def rowFrame := frame (rows sh) rowTag
def crossFrame := frame (crosses sh) crossTag

variable (pr : Digest)

def back (bp : Input) := bp.length - size (crosses sh) crossTag - WhirRowReplay.stride pr tag

theorem position {gp gn : Input} {gamma : K} {u : World} {log : List Observation}
    (done : WhirGamma.completed pr tag gp gn gamma u log) (v : (crosses sh).Val) :
    back sh pr (gn ++ crossFrame sh v) = gp.length ∧
    (gn ++ crossFrame sh v).take (back sh pr (gn ++ crossFrame sh v)) = gp := by
  obtain ⟨_,_,hd,_⟩ := done
  obtain ⟨sz,old⟩ := WhirRowReplay.extension pr tag hd
  have eq : back sh pr (gn ++ crossFrame sh v) = gp.length := by
    rw [back,List.length_append,crossFrame,frame_length,sz]
    omega
  exact ⟨eq,by rw [eq,List.take_append_of_le_length (by omega),old]⟩

variable {p r t h : ℕ}

structure Present (p : ℕ) (i : Fin sh.stages.val) where
  table : Fin (sh.tables i).val
  row : ℕ
  fits : (row+1)*(4+p) ≤ (sh.cells i table).val
  off : Fin (sh.queries i).val → ℕ

structure Missing where
  vector : Fin sh.missing.val
  row : Fin (sh.counts vector).val
  off : ℕ

variable {sh}
def record {i : Fin sh.stages.val} (data : (rows sh).Val) (a : Present sh p i)
    (j : Fin (sh.queries i).val) : Record p where
  row := a.row
  off := a.off j
  masked k := baseValue (data i a.table j ⟨a.row * (4+p) + k.val,by
    have le := a.fits
    rw [Nat.succ_mul] at le
    have hk : k.val < 4+p := k.isLt
    omega⟩)

def missing (data : (crosses sh).Val) (a : Missing sh) :=
  WhirStageRows.cross (extValue (data a.vector a.row)) a.off

/-- Stage weights may have an NTT transpose. Only a plain stage is used
for direct recovery of the physical matrix lanes. -/
structure Part (sh : Shape) (p r : ℕ) (i : Fin sh.stages.val) where
  degree : ℕ
  width : (sh.queries i).val * (4+p) = degree+1
  query : Fin (sh.queries i).val → Query p
  route : Fin r → Present sh p i ⊕ Missing sh
  transpose : (ℕ → K) → ℕ → K

variable {i : Fin sh.stages.val} (a : Part sh p r i)
def stage (data : (rows sh).Val) : Stage p r a.degree :=
  ⟨_,a.width,a.query,fun j => (a.route j).elim (fun ref => some (record data ref)) (fun _ => none)⟩

def claim (data : (rows sh).Val) (cross : (crosses sh).Val) (gamma : K) (j : Fin r) :=
  (a.route j).elim (fun ref => WhirStageRows.queried (stage a data) (record data ref) gamma)
    (missing cross)

structure Book (sh : Shape) (p r t : ℕ) where
  count : t+1 = sh.stages.val
  parts : ∀ j : Fin (t+1), Part sh p r (finCongr count j)

variable (book : Book sh p r t)
def assemble (data : (rows sh).Val) (cross : (crosses sh).Val) (gamma : K) : Packet r t where
  weights j := (book.parts j).transpose
    (WhirJointWeights.compress (WhirStageRows.forms (stage (book.parts j) data)) gamma)
  claims k j := claim (book.parts j) data cross gamma k

theorem installed (data : (rows sh).Val) (cross : (crosses sh).Val) (gamma : K)
    (j : Fin (t+1)) (plain : (book.parts j).transpose = id) :
    WhirStageRows.Installed (stage (book.parts j) data) (assemble book data cross gamma) gamma j := by
  refine ⟨by simp only [assemble,plain,id_eq],?_⟩
  intro k v hit
  simp only [stage] at hit
  simp only [assemble,claim]
  cases eq : (book.parts j).route k with
  | inl ref =>
    rw [eq] at hit
    have hv : record data ref = v := Option.some.inj hit
    subst v
    rfl
  | inr ref =>
    rw [eq] at hit
    contradiction

def parser (j : Fin (t+1)) : Decode p r (book.parts j).degree :=
  fun _ _ gp => stage (book.parts j) (decode (rows sh) gp)

def builder : Assemble r t := fun _ _ bp gamma =>
  assemble book (decode (rows sh) (bp.take (back sh pr bp))) (decode (crosses sh) bp) gamma

theorem parse (j : Fin (t+1)) (par : Parent) (old : WhirMultiProof.Cache)
    (pre : Input) (data : (rows sh).Val) :
    parser book j par old (pre ++ rowFrame sh data) = stage (book.parts j) data := by
  rw [parser,rowFrame,decode_frame]

theorem build (par : Parent) (old : WhirMultiProof.Cache)
    (pre gn : Input) (data : (rows sh).Val) (cross : (crosses sh).Val)
    {gamma : K} {u : World} {log : List Observation}
    (done : WhirGamma.completed pr tag (pre ++ rowFrame sh data) gn gamma u log) :
    builder pr book par old (gn ++ crossFrame sh cross) gamma = assemble book data cross gamma := by
  rw [builder,(position sh pr done cross).2,rowFrame,decode_frame,crossFrame,decode_frame]


open WhirCacheAgreement (Commitments All)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask packet)
open WhirEtaBase (Extraction)
open WhirJointSource (Placement physical Layout Fits)
open WhirLiftSource (Rep original)
open WhirGkrBooks (Located schema Schema)
open WhirGkrTree (Identity)
open WhirDeltaParent (child)
open WhirStageTrial (Safe betaTag Run)
open WhirStageRows (Registered aggregate)
open WhirLiftPhysical (tables)
open WhirMerkleCache (cache)
open WhirLiftCache (Groups words)
open WhirGamma (completed chain firstTag secondTag)
open WhirRowSearch (multiLabel)
open WhirJointWeights (compress)
open WhirJointBatch (Measured main)
open WhirLiftBatch (Row)
open WhirAgreement (mix)
open WhirOtp (Memory)

variable {S R : Type} {m g aSize : ℕ} {step : S → OracleMachine.Command S R}
    {start : S} {q index : ℕ} {pr ctx : Digest}
    {cfg : WhirOodBinding.Config 15 2 13 106 aSize}
    {groups : Parent → Groups g r} {run : Run m}

variable {s : WhirLookupRegistration.Setup} {n l : ℕ} {u : World}
    {c : WhirGkrLayout.Chain s n l} {data : WhirGkrTerminal.Data s}
    {z : WhirLiftSource.Lift c data} {comm : Commitments} {late : Cache}
    {packData : Data} {b : K} {mask : Mask}

variable (part : Part sh data.shape.extra r i) (pos : Placement c data z r 18)

def Aligned (values : (rows sh).Val) :=
  ∀ rep : Rep data, ∃ e : Fin (sh.queries i).val,
    (part.query e).xs = ((original c data).toList.take z.depth) ∧
    ∀ j : Fin (z.count rep), ∃ ref, part.route (pos.row rep j) = Sum.inl ref ∧
      ref.row = j.val ∧ ref.off e = (z.rows rep).off ∧
      (record values ref e).masked = (z.rows rep).masked j

theorem registered (values : (rows sh).Val) (ok : Aligned part pos values) :
    Registered (stage part values) pos := by
  intro rep
  obtain ⟨e,he,hj⟩ := ok rep
  refine ⟨e,he,?_⟩
  intro j
  obtain ⟨ref,hit,row,off,masked⟩ := hj j
  refine ⟨record values ref,by simp only [stage,hit,Sum.elim_inl],?_⟩
  change Record.mk (ref.off e) ref.row (record values ref e).masked = _
  rw [off,row,masked]
  rfl

variable (bk : Book sh data.shape.extra r t) (j : Fin (t+1))

theorem verify (plain : (bk.parts j).transpose = id)
    (ok : Safe groups step start q pr ctx index cfg run (parser bk j)
      (back sh pr) (builder pr bk) u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (e : Extraction ((packet comm late packData b mask).frame cfg))
    (desc : Parent → Schema s) (layout : Parent → Layout s r 18) (aux : Memory)
    (result : WhirLiftFreeze.Result (WhirJointBatch.source desc layout groups)
      pr step start q index u comm c data z (e.base 0) aux) :
    ∃ par first final, Located pr step start q index u comm c par first final ∧
      ∀ pos : Placement c data z r 18, desc par = schema data → Fits c data z pos (layout par) →
      ∀ (prefixBytes gn bn : Input) (values : (rows sh).Val) (cross : (crosses sh).Val) (gamma beta : K),
      let gp := prefixBytes ++ rowFrame sh values
      let bp := gn ++ crossFrame sh cross
      (child pr par u).input <+: gp →
      completed pr tag gp gn gamma (shared u) (history step q start u).2 →
      completed pr betaTag bp bn beta (shared u) (history step q start u).2 →
      Aligned (bk.parts j) pos values →
      let packet' := assemble bk values cross gamma
      ∀ (pre last suffix next post : Input) (coeff : Fin m → K) (x y : K),
      pre.length = run.len → run.w pre = compress packet'.weights beta →
      chain pr multiLabel (shared u) (history step q start u).2 last m pre coeff →
      completed pr firstTag (last ++ suffix) next x (shared u) (history step q start u).2 →
      completed pr secondTag next post y (shared u) (history step q start u).2 →
      let v := fun i : Fin m => run.rows pre i.val
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (run.w pre) (run.alpha pre)
        (run.init pre + mix v coeff) x y →
      ∀ Y : Fin r → Row (2^20), (∀ i, Y i = run.init pre ∨ ∃ j, Y i = v j) →
      (∀ i, (Y i).1 = words (groups par) 19 1 (cache step start q u) i) →
      (∀ i, (Y i).2.1 = (aggregate (packet'.claims i) beta).read (e.base 0)) →
      ∃ vals tails, Measured 18 (run.w pre) (run.alpha pre) Y vals tails ∧
        Identity c data (tables c data z (physical c data z pos vals)) (e.base 0) aux := by
  obtain ⟨par,fst,final,loc,good⟩ := WhirStageTrial.verify cfg (parser bk j) ok domain held e
    desc layout aux result
  refine ⟨par,fst,final,loc,?_⟩
  intro placement hs hl pre gn bn values cross gamma beta gp bp pref draw drawB align
  have pass := good placement hs hl gp gn gamma bp bn beta pref draw (List.prefix_append _ _)
    (position sh pr draw cross).1 drawB
  dsimp only [gp,bp] at pass
  rw [parse,build pr bk _ _ pre gn values cross draw] at pass
  exact pass (registered _ _ _ align) j (installed bk _ _ _ j plain)


/-- Public row and query indices for one branch. The masked values enter
only through the decoded row frame. -/
structure Registration (c : WhirGkrLayout.Chain s n l) (d : WhirGkrTerminal.Data s)
    (part : Part sh d.shape.extra r i) where
  depth : ℕ
  fits : depth ≤ d.shape.vars
  width : 2^((original c d).toList.take depth).length * (4+d.shape.extra) ≤ 2^18
  count : Rep d → ℕ
  layout : ∀ rep, MatrixFold.Cube ((original c d).toList.drop depth).length →
    Option (Fin (count rep))
  row : ∀ rep, Fin (count rep) → Fin r
  query : Rep d → Fin (sh.queries i).val
  low : ∀ rep, (part.query (query rep)).xs = (original c d).toList.take depth
  off : Rep d → ℕ
  cap : ∀ rep, off rep + count rep * (4+d.shape.extra) ≤ WhirStageWeights.usable
  ref : ∀ rep, Fin (count rep) → Present sh d.shape.extra i
  route : ∀ rep j, part.route (row rep j) = .inl (ref rep j)
  number : ∀ rep j, (ref rep j).row = j.val
  address : ∀ rep j, (ref rep j).off (query rep) = off rep

variable (reg : Registration c data part)

def construct (values : (rows sh).Val) : WhirLiftSource.Lift c data where
  depth := reg.depth
  fits := reg.fits
  count := reg.count
  rows rep := ⟨reg.off rep,
    fun j => (record values (reg.ref rep j) (reg.query rep)).masked,reg.cap rep⟩
  layout := reg.layout

def place (values : (rows sh).Val) : Placement c data (construct part reg values) r 18 :=
  ⟨reg.row,reg.width⟩

theorem aligned (values : (rows sh).Val) :
    Aligned part (place part reg values) values := by
  intro rep
  exact ⟨reg.query rep,reg.low rep,fun j =>
    ⟨reg.ref rep j,reg.route rep j,reg.number rep j,reg.address rep j,rfl⟩⟩

def publicLayout : Layout s r 18 :=
  Function.extend (WhirLiftPhysical.root data)
    (WhirJointSource.point c data (construct part reg (rows sh).zero) (place part reg (rows sh).zero))
    (fun _ _ => none)

theorem fits (values : (rows sh).Val) :
    Fits c data (construct part reg values) (place part reg values) (publicLayout part reg) := by
  intro rep
  rw [publicLayout,(WhirLiftPhysical.unique data).extend_apply]
  rfl


open WhirLiftBatch (unblind unblind_fold)
open WhirOtp (rowPad pad wire residual check_iff recorded)
open WhirStageRows (Claim)
open WhirAuxLinear (combine)

/-- One complete multi-root batch, in flattened table and row order. -/
structure Batch (r t : ℕ) where
  init : Row (2^20)
  offset : ℕ
  word : Fin r → Fin (2^20) → K
  deep : Fin r → Fin 2 → K
  alpha : Fin 2 → K
  pkt : Packet r t
  beta : K
  mem : Memory

variable (bch : Batch r t)
def terms (i : ℕ) (j : Fin (t+1)) :=
  if h : i < r then (bch.pkt.claims ⟨i,h⟩ j).terms else []

def masked (i : Fin r) : Row (2^20) :=
  (bch.word i,combine (fun j => (bch.pkt.claims i j).masked) bch.beta,bch.deep i)

def unmasked (i : Fin r) :=
  unblind (masked bch i) (rowPad bch.mem bch.beta (terms bch) i.val)

theorem unmasked_eq (i : Fin r) :
    (unmasked bch i).2.1 = (aggregate (bch.pkt.claims i) bch.beta).read bch.mem := by
  simp only [unmasked,unblind,masked,rowPad,terms,i.isLt,↓reduceDIte,aggregate,
    Claim.read,WhirStageWeights.packed_eval,combine]

theorem otp (coeff : Fin r → K) (y : K)
    (check : residual bch.mem (wire bch.offset bch.beta (terms bch) coeff) y = 0) :
    unblind bch.init (pad bch.mem bch.offset) + mix (unmasked bch) coeff =
      unblind (bch.init + mix (masked bch) coeff) y := by
  have eq := (check_iff _ _ _ _ _ _).mp ((recorded _ _ _).mp check)
  rw [eq]
  exact unblind_fold _ _ _ (fun i => rowPad bch.mem bch.beta (terms bch) i.val) _

variable (L : ℕ) (read : Input → Batch r t)

def plan : Run r where
  len := L
  w pre := compress (read pre).pkt.weights (read pre).beta
  alpha pre := (read pre).alpha
  init pre := unblind (read pre).init (pad (read pre).mem (read pre).offset)
  rows pre k := if h : k < r then unmasked (read pre) ⟨k,h⟩ else 0

theorem plan_row (pre : Input) (i : Fin r) :
    (plan L read).rows pre i.val = unmasked (read pre) i := by
  simp [plan,i.isLt]


theorem finish (registration : Registration c data (bk.parts j)) (values : (rows sh).Val)
    (plain : (bk.parts j).transpose = id)
    (ok : Safe groups step start q pr ctx index cfg (plan L read) (parser bk j)
      (back sh pr) (builder pr bk) u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (e : Extraction ((packet comm late packData b mask).frame cfg)) (aux : Memory)
    (result : WhirLiftFreeze.Result (WhirJointBatch.source (fun _ => schema data)
      (fun _ => publicLayout (bk.parts j) registration) groups)
      pr step start q index u comm c data (construct (bk.parts j) registration values) (e.base 0) aux) :
    ∃ par first final, Located pr step start q index u comm c par first final ∧
      ∀ (head gn bn : Input) (cross : (crosses sh).Val) (gamma beta : K),
      let gp := head ++ rowFrame sh values
      let bp := gn ++ crossFrame sh cross
      (child pr par u).input <+: gp →
      completed pr tag gp gn gamma (shared u) (history step q start u).2 →
      completed pr betaTag bp bn beta (shared u) (history step q start u).2 →
      ∀ (pre last suffix next post : Input) (coeff : Fin r → K) (x y maskValue : K),
      let d := read pre
      pre.length = L → d.pkt = assemble bk values cross gamma → d.beta = beta →
      d.mem = e.base 0 → d.word = words (groups par) 19 1 (cache step start q u) →
      chain pr multiLabel (shared u) (history step q start u).2 last r pre coeff →
      completed pr firstTag (last ++ suffix) next x (shared u) (history step q start u).2 →
      completed pr secondTag next post y (shared u) (history step q start u).2 →
      residual d.mem (wire d.offset d.beta (terms d) coeff) maskValue = 0 →
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (compress d.pkt.weights d.beta) d.alpha
        (unblind (d.init + mix (masked d) coeff) maskValue) x y →
      let z := construct (bk.parts j) registration values
      let pos := place (bk.parts j) registration values
      ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
        Identity c data (tables c data z (physical c data z pos vals)) (e.base 0) aux := by
  obtain ⟨par,fst,final,loc,good⟩ := verify bk j plain ok domain held e _ _ aux result
  refine ⟨par,fst,final,loc,?_⟩
  intro head gn bn cross gamma beta gp bp pref draw drawB pre last suffix next post coeff
    x y maskValue d len pkt betaEq memEq wordEq runs one two check innerOk
  have pass := good (place _ registration values) rfl (fits _ registration values)
    head gn bn values cross gamma beta pref draw drawB (aligned _ registration values)
  have weights : (plan L read).w pre = compress (assemble bk values cross gamma).weights beta := by
    change compress d.pkt.weights d.beta = _
    rw [pkt,betaEq]
  apply pass pre last suffix next post coeff x y len weights runs one two _ (unmasked d)
  · intro i
    exact .inr ⟨i,(plan_row L read pre i).symm⟩
  · exact fun i => congrFun wordEq i
  · intro i
    rw [unmasked_eq,pkt,betaEq,memEq]
  · have v : (fun i : Fin r => (plan L read).rows pre i.val) = unmasked d :=
      funext (plan_row L read pre)
    rw [v]
    rw [← otp d coeff maskValue check] at innerOk
    exact innerOk

end
end FormalProof4FHE.HasteBoots.WhirStageWire
