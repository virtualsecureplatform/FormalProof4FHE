module
public import FormalProof4FHE.HasteBoots.WhirByteTransfer

@[expose] public section
/-! Keep all primary observations, but complete only keys that can be read
by the extraction report or the final release check. -/
namespace FormalProof4FHE.HasteBoots.WhirScopedReplay
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared view seen)
open WhirMerkleCache (keys cache mem_keys reveal reveal_eq truthful_view history_eq prefix_seen)
open WhirMultiProof (Cache metadata plain word)
open WhirLiftCache (Groups Block column words)
open WhirPacketMass (logs weight logOf)
open WhirPreludeCases (tape)
open WhirSharedPath (pack)
open scoped Classical

theorem read_eq {a b : Cache} {P : Type} (enc : P → Input) (fallback : P) (root : Digest)
    (same : ∀ p, a (enc p) = b (enc p)) :
    WhirMultiProof.resolve a enc fallback root = WhirMultiProof.resolve b enc fallback root := by
  simp only [WhirMultiProof.resolve,same]

/-- A node at depth h from the root combines the two children at that
position. Both the level and the parent index must be in range. -/
def branch (depth : ℕ) (x : Input) :=
  ∃ h < depth, ∃ j < 2^h, ∃ p, x = WhirMultiProof.node (depth-h) j p

theorem path {a b : Cache} {depth : ℕ} (same : ∀ x, branch depth x → a x = b x)
    (root : Digest) (h i : ℕ) (level : h ≤ depth) (pos : i < 2^h) :
    WhirMultiProof.frozen a root depth h i = WhirMultiProof.frozen b root depth h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    have parent : i/2 < 2^h := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using pos
    rw [WhirMultiProof.frozen,WhirMultiProof.frozen,ih _ (by omega) parent]
    have eq (p) := same _ ⟨h,level,i/2,parent,p,rfl⟩
    rw [read_eq _ _ _ eq]

def encoded (ctx : Digest) (r : ℕ) (x : Input) :=
  ∃ (i : Fin (2^19)) (v : Block r 1), x = column ctx i.val v

/-- A row can only read a descriptor or column of its assigned group. -/
def table {g r : ℕ} (G : Groups g r) (x : Input) :=
  ∃ t : Fin r, let group := G.group (G.row t).1
               (∃ d, x = WhirLiftCache.bound group.ctx d) ∨ encoded group.ctx group.rows x

theorem column_eq {a b : Cache} {ctx : Digest} {r : ℕ}
    (nodes : ∀ x, branch 19 x → a x = b x)
    (leaves : ∀ x, encoded ctx r x → a x = b x) (root : Digest) (i : Fin (2^19)) :
    word (column (r := r) (k := 1) ctx) 0 a root 19 i.val =
      word (column ctx) 0 b root 19 i.val := by
  rw [word,word,path nodes _ _ _ le_rfl i.isLt]
  have eq (v : Block r 1) := leaves _ ⟨i,v,rfl⟩
  exact read_eq _ _ _ eq

theorem columns {a b : Cache} {g r : ℕ} (G : Groups g r)
    (nodes : ∀ x, branch 19 x → a x = b x)
    (same : ∀ x, table G x → a x = b x) : words G 19 1 a = words G 19 1 b := by
  funext t j
  let group := G.group (G.row t).1
  have tree : WhirLiftCache.descriptor group a = WhirLiftCache.descriptor group b := by
    have eq (d) := same _ ⟨t,.inl ⟨d,rfl⟩⟩
    simp only [WhirLiftCache.descriptor,WhirMultiProof.resolve,group,eq]
  have leaf := column_eq nodes (ctx := group.ctx) (r := group.rows)
    (fun x h => same x ⟨t,.inr h⟩)
  dsimp only [group] at tree leaf
  simp only [words,WhirLiftCache.blockAt,tree,leaf]

theorem mask_eq {a b : Cache} {ctx : Digest}
    (nodes : ∀ x, branch 19 x → a x = b x)
    (leaves : ∀ x, encoded ctx 4 x → a x = b x) (root : Digest) :
    WhirMainColumns.mask a ctx root = WhirMainColumns.mask b ctx root := by
  funext j
  simp only [WhirMainColumns.mask,column_eq nodes leaves]

/-- Inputs used by the grouped frame. The descriptor count is a 32-bit
field and the frame uses 15 address bits and four base elements per row. -/
def auxiliary (ctx : Digest) (x : Input) :=
  (∃ d, x = WhirMultiProof.bound ctx d) ∨
  ∃ (i : Fin (2^15)) (m : Fin (2^32)) (_ : 0 < m.val)
    (v : Fin m.val → Fin (2^2) → WhirMultiProof.Raw), x = plain ctx i.val v

def Same (ctx : Digest) (a b : Cache) := ∀ x, branch 15 x ∨ auxiliary ctx x → a x = b x

section
variable {a b : Cache} {ctx : Digest} (same : Same ctx a b)
include same

theorem resolve_eq {P : Type} (enc : P → Input) (fallback : P) (root : Digest)
    (ok : ∀ p, auxiliary ctx (enc p)) :
    WhirMultiProof.resolve a enc fallback root = WhirMultiProof.resolve b enc fallback root := by
  have eq (p) := same _ (.inr (ok p))
  simp only [WhirMultiProof.resolve,eq]

theorem descriptor (root : Digest) : metadata ctx a root = metadata ctx b root :=
  resolve_eq same _ _ _ fun p => .inl ⟨p,rfl⟩

theorem leaf (root : Digest) (i : Fin (2^15)) (m : ℕ) (pos : 0 < m) (cap : m < 2^32) :
    word (fun j => plain ctx j (m := m) (n := 2^2)) 0 a root 15 i.val =
    word (fun j => plain ctx j (m := m) (n := 2^2)) 0 b root 15 i.val := by
  rw [word,word,path (depth := 15) (fun x h => same x (.inl h)) _ _ _ le_rfl i.isLt]
  exact resolve_eq same _ _ _ fun v => .inr ⟨i,⟨m,cap⟩,pos,v,rfl⟩

theorem projected (d : WhirMultiProof.Descriptor) (i : Fin (2^15)) (j : Fin (2^2)) :
    WhirBatchBridge.cell ctx (WhirBatchBridge.project a d) i j =
    WhirBatchBridge.cell ctx (WhirBatchBridge.project b d) i j := by
  unfold WhirBatchBridge.project
  split
  next h =>
    simp only [WhirBatchBridge.cell,WhirMultiProof.GroupProof.data,
      leaf same d.tree i _ (Nat.zero_lt_of_lt h) d.count.isLt]
  · simp only [WhirBatchBridge.cell,WhirMultiProof.GroupProof.data,
      leaf same d.tree i 1 (by decide) (by decide)]

end

theorem frame {a b : Cache} (inst : WhirSharedPath.Instance) (same : Same inst.commitments.ctx a b)
    (data : WhirBatchBridge.Data)
    (beta : WhirGoldFour.K) {g : ℕ} (cfg : WhirOodBinding.Config 15 2 13 106 g) :
    (pack inst a data beta).frame cfg = (pack inst b data beta).frame cfg := by
  have rows (i : Fin (2^15)) (j : Fin (2^2)) :
      WhirMultiProof.rows (pack inst a data beta).base (pack inst a data beta).mask
        inst.commitments.ctx 15 i j =
      WhirMultiProof.rows (pack inst b data beta).base (pack inst b data beta).mask
        inst.commitments.ctx 15 i j := by
    unfold WhirMultiProof.rows
    congr 1
    · funext t
      change WhirBatchBridge.cell _ (WhirBatchBridge.base _ a t) i j =
        WhirBatchBridge.cell _ (WhirBatchBridge.base _ b t) i j
      rw [WhirBatchBridge.base,WhirBatchBridge.base,descriptor same,projected same]
    · simp only [pack,WhirBatchBridge.packet,WhirAuxMask.frozenMask,WhirMultiProof.GroupProof.data,
        leaf same inst.maskRoot i 4 (by decide) (by decide)]
  unfold WhirEtaBase.Packet.frame WhirEtaTransfer.grouped
  simp only [show (pack inst a data beta).ctx = inst.commitments.ctx from rfl,rows]
  rfl


structure Scope where
  ctx : Digest
  key : Input
  final : Input → Prop

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (select : S ⊕ R → Scope) {u v : World}

open WhirMerkleCache (cut cut_le exists_cut)
open WhirStoppedCache (before)
open WhirRowSearch (streamKey)

def window (w : World) :=
  before step start q (select (history step q start w).1).key w

def needed (w : World) (x : Input) :=
  (select (history step q start w).1).final x ∨
    ((branch 15 x ∨ auxiliary (select (history step q start w).1).ctx x) ∧
    seen step x (window step start q select w) start w = true)

theorem stopped (stop : ℕ → ((S ⊕ R) × List Observation) → Prop)
    (hist : ∀ j ≤ q, history step j start v = history step j start u) :
    cut step start stop q v = cut step start stop q u := by
  have aux (w z : World) (h : ∀ j ≤ q, history step j start z = history step j start w) :
      cut step start stop q z ≤ cut step start stop q w := by
    apply Nat.find_min' (exists_cut step start stop q z)
    rw [h _ (cut_le step start stop q w)]
    exact Nat.find_spec (exists_cut step start stop q w)
  exact le_antisymm (aux u v hist) (aux v u fun j le => (hist j le).symm)

theorem window_eq (hist : ∀ j ≤ q, history step j start v = history step j start u) :
    window step start q select v = window step start q select u := by
  unfold window before
  rw [hist q le_rfl,stopped step start q _ hist]

theorem needed_eq (hist : ∀ j ≤ q, history step j start v = history step j start u) :
    needed step start q select v = needed step start q select u := by
  funext x
  unfold needed seen
  rw [hist q le_rfl,window_eq step start q select hist,
    hist _ (show window step start q select u ≤ q by unfold window before; apply cut_le)]

theorem prefixes (h : Agrees v ((history step q start u).2.map view)) :
    ∀ j ≤ q, history step j start v = history step j start u :=
  fun j le => history_eq step start j u v (fun o ho =>
    h o (((OracleMachine.log_prefix step j q le start (shared u)).map view).subset ho))

def trace (w : World) : Execution Unit :=
  let obs := (history step q start w).2
  WriterT.mk ((),obs.map view ++
    ((keys obs).dedup.filter (fun x => decide (needed step start q select w x))).map (reveal w))

def record (w : World) := (trace step start q select w).run.2

theorem replay : Replayable (trace step start q select) := by
  constructor
  · intro w
    refine (agrees_append _ _ _).mpr ⟨truthful_view step start q w,?_⟩
    intro o h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp [Matches,reveal,bytes]
  · intro w z h
    simp only [trace,WriterT.run_mk,agrees_append] at *
    rw [history_eq step start q w z h.1,needed_eq step start q select (prefixes step start q h.1)]
    congr 2
    apply List.map_congr_left
    intro x hx
    simp only [reveal,bytes,reveal_eq w z x (h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩))]

theorem subset (w : World) : footprint (record step start q select w) ⊆
    footprint (logOf step start q w) := by
  intro c h
  obtain ⟨o,m,mem⟩ := Finset.mem_biUnion.mp h
  refine Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr ?_,mem⟩
  rcases List.mem_append.mp (List.mem_toFinset.mp m) with left | right
  · exact List.mem_append_left _ left
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp right
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_dedup.mp (List.mem_filter.mp hx).1,rfl⟩)

theorem stable {j : ℕ} (le : j ≤ q) (eq : record step start q select v = record step start q select u) :
    history step j start v = history step j start u ∧
      (∀ x, needed step start q select u x → cache step start j v x = cache step start j u x) := by
  have h : Agrees v (record step start q select v) := (replay step start q select).truthful v
  rw [eq] at h
  obtain ⟨actual,extra⟩ := (agrees_append _ _ _).mp h
  have he := history_eq step start j u v (fun o ho =>
    actual o (((OracleMachine.log_prefix step j q le start (shared u)).map view).subset ho))
  refine ⟨he,?_⟩
  intro x rel
  have same : seen step x j start v = seen step x j start u := by unfold seen; rw [he]
  unfold cache
  rw [same]
  by_cases hx : seen step x j start u = true
  · simp only [hx,↓reduceIte]
    exact congrArg some (reveal_eq u v x (extra _ (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨List.mem_dedup.mpr ((mem_keys _ _).mpr (prefix_seen step start le u x hx)),
        decide_eq_true rel⟩,rfl⟩)))
  · simp [hx]


theorem prior (eq : record step start q select v = record step start q select u)
    (d : Digest) (tag pre : Input) (ctx : Digest)
    (hit : (select (history step q start u).1).key = streamKey d tag pre)
    (domain : (select (history step q start u).1).ctx = ctx) :
    Same ctx (WhirCacheAgreement.oldAt step start q d tag pre v)
      (WhirCacheAgreement.oldAt step start q d tag pre u) := by
  have hist := fun j le => (stable step start q select (j := j) le eq).1
  unfold WhirCacheAgreement.oldAt WhirStoppedCache.frozenCache before
  rw [stopped step start q _ hist]
  have atCut : window step start q select u = before step start q (streamKey d tag pre) u := by
    rw [window,hit]
  intro x hx
  by_cases yes : seen step x (before step start q (streamKey d tag pre) u) start u = true
  · apply (stable step start q select (cut_le _ _ _ _ _) eq).2
    rw [needed,domain,atCut]
    exact .inr ⟨hx,yes⟩
  · have he := hist _ (show before step start q (streamKey d tag pre) u ≤ q from cut_le _ _ _ _ _)
    unfold before at he yes
    unfold seen at yes
    unfold cache seen
    rw [he]
    simp [yes]

variable {n m index : ℕ} {pr : Digest}

open WhirStageReader (Spec planAt)
open WhirRootRegistration (Registry packets root)
open WhirLookupRegistration (Prelude)
open WhirForkVerifier (Wire Output)
open WhirAuxFork (Parent)
open WhirWireAudit (prog ExtractionReport)
open WhirTableInput (passes parsed groups payload)
open WhirMainStages (Machine)

open WhirLookupRegistration (Setup)


def finalKeys {gl gr rl rr : ℕ} (left : Groups gl rl) (right : Groups gr rr)
    (lc rc : Digest) (x : Input) :=
  branch 19 x ∨ table left x ∨ table right x ∨ encoded lc 4 x ∨ encoded rc 4 x

/-- Each existentially selected parent in the extraction report has the
same auxiliary root as the primary output. Only that layout is needed. -/
theorem result_eq {s : Setup} {g r : ℕ} (book : Digest → WhirRootRegistration.Entry s r)
    (group : Digest → Groups g r) (comm : WhirCacheAgreement.Commitments)
    (c : WhirGkrLayout.Chain s n m) (d : WhirGkrTerminal.Data s)
    (z : WhirLiftSource.Lift c d) (a aux : WhirOtp.Memory)
    (hist : history step q start v = history step q start u)
    (eq : words (group (comm.roots 0)) 19 1 (cache step start q v) =
      words (group (comm.roots 0)) 19 1 (cache step start q u)) :
    WhirLiftFreeze.Result (WhirRootRegistration.source book (fun p => group p.aux))
      pr step start q index v comm c d z a aux ↔
    WhirLiftFreeze.Result (WhirRootRegistration.source book (fun p => group p.aux))
      pr step start q index u comm c d z a aux := by
  let src := WhirRootRegistration.source book (fun p => group p.aux)
  unfold WhirLiftFreeze.Result
  apply exists_congr
  intro p
  apply exists_congr
  intro first
  apply exists_congr
  intro post
  rw [WhirExtractionReplay.located_iff hist]
  apply and_congr_right
  intro loc
  rw [loc.2.1] at eq
  change words (src.groups p) 19 1 _ = words (src.groups p) 19 1 _ at eq
  rw [eq]

/-- The primary output determines the stopping key. On an unfinished
or rejected primary run no accepted report is required. -/
def eta {k gl gr rl rr : ℕ} (pr ctx : Digest) (lg : Digest → Groups gl rl)
    (rg : Digest → Groups gr rr) (lc rc : Digest) :
    S ⊕ Option (WhirForkVerifier.Result k) → Scope
  | .inr (some (a,_,o)) => ⟨ctx,streamKey pr WhirSharedSumcheck.etaTag o.preEta,
      finalKeys (lg (root a)) (rg (root a)) lc rc⟩
  | _ => ⟨ctx,[],fun _ => False⟩

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) [NeZero k]
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (lg : Digest → WhirLiftCache.Groups gl rl) (rg : Digest → WhirLiftCache.Groups gr rr)
    (run : WhirForkExecution.Check (WhirForkVerifier.Result k))

variable {q : ℕ} {lc rc : Digest}


omit [NeZero k] in
theorem binding_eq {a b : Cache} (lc rc : Digest)
    (wl : (p : Parent) → WhirMainWire.Wire (lg (root p)))
    (wr : (p : Parent) → WhirMainWire.Wire (rg (root p))) (p : Parent)
    (same : ∀ x, finalKeys (lg (root p)) (rg (root p)) lc rc x → a x = b x) :
    WhirWireAudit.binding l z pr reg lg rg lc rc wl wr p a ↔
      WhirWireAudit.binding l z pr reg lg rg lc rc wl wr p b := by
  have nodes := fun x h => same x (.inl h)
  have left := columns (lg (root p)) nodes (fun x h => same x (.inr (.inl h)))
  have right := columns (rg (root p)) nodes (fun x h => same x (.inr (.inr (.inl h))))
  have ml := mask_eq (ctx := lc) nodes (fun x h => same x (.inr (.inr (.inr (.inl h)))))
  have mr := mask_eq (ctx := rc) nodes (fun x h => same x (.inr (.inr (.inr (.inr h)))))
  simp only [WhirWireAudit.binding,WhirMainWire.Bound,left,right,ml,mr]

set_option maxHeartbeats 600000 in
theorem reportVia_eq
    (select : ∀ {f : WhirEtaTransfer.Frame}, (WhirEtaBase.Extraction f → Prop) → Prop)
    (eq : record (WhirRepresentative.step k) run q (eta pr ctx lg rg lc rc) v =
      record (WhirRepresentative.step k) run q (eta pr ctx lg rg lc rc) u)
    (a : Parent) (p : Wire k) (o : Output k)
    (hit : (history (WhirRepresentative.step k) q run v).1 = .inr (some (a,p,o))) :
    WhirWireAudit.reportVia (index := index) l z pow18 pr q reg ctx lg rg select run v a p o ↔
    WhirWireAudit.reportVia (index := index) l z pow18 pr q reg ctx lg rg select run u a p o := by
  obtain ⟨hist,mem⟩ := stable _ _ _ _ (le_refl q) eq
  have ag (x : Input) (h : finalKeys (lg (root a)) (rg (root a)) lc rc x) :=
    mem x (.inl (by rw [← hist,hit]; exact h))
  have nodes := fun x h => ag x (.inl h)
  have left := columns (lg (root a)) nodes (fun x h => ag x (.inr (.inl h)))
  have right := columns (rg (root a)) nodes (fun x h => ag x (.inr (.inr (.inl h))))
  unfold WhirWireAudit.reportVia
  dsimp only
  have old := prior _ _ _ _ eq pr WhirSharedSumcheck.etaTag o.preEta ctx (by rw [← hist,hit]; rfl)
    (by rw [← hist,hit]; rfl)
  let pub := WhirMultiplicity.publicData ctx (WhirGkrCircuit.registered (WhirTerminalMachine.design
    (WhirLiftTerminal.jobs (WhirStageReader.stages l z (packets reg)))))
  let i := WhirForkVerifier.inst pub a p (WhirForkVerifier.stage pub a p o.batch o.lin o.fold) o.beta
  erw [frame i old]
  apply and_congr
  · apply forall_congr'
    intro j
    erw [descriptor old]
    rfl
  have L := result_eq (n := n) (m := m) (index := index) (pr := pr) (u := u) (v := v)
    (WhirRepresentative.step k) run q
    (WhirRootRegistration.first reg) lg i.commitments
  have R := result_eq (n := n) (m := m) (index := index) (pr := pr) (u := u) (v := v)
    (WhirRepresentative.step k) run q
    (WhirRootRegistration.second reg) rg i.commitments
  apply iff_of_eq
  apply congrArg
  funext e
  erw [L _ _ _ _ _ hist left,R _ _ _ _ _ hist right]
  apply propext
  simp only [WhirAddressIdentity.Proven,WhirExtractionReplay.located_iff hist]
  rfl

set_option maxHeartbeats 600000 in
theorem report_eq
    (eq : record (WhirRepresentative.step k) run q (eta pr ctx lg rg lc rc) v =
      record (WhirRepresentative.step k) run q (eta pr ctx lg rg lc rc) u)
    (a : Parent) (p : Wire k) (o : Output k)
    (hit : (history (WhirRepresentative.step k) q run v).1 = .inr (some (a,p,o))) :
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run v a p o ↔
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run u a p o := by
  exact reportVia_eq l z pow18 reg ctx lg rg run (fun P => Exists P) eq a p o hit

end

open WhirExtractionReplay (cell)
def records := (logs step start q).image (fun l => record step start q select (tape l))

theorem present (w : World) : record step start q select w ∈ records step start q select := by
  refine Finset.mem_image.mpr ⟨_,WhirPacketMass.present step start q w,?_⟩
  have truth := (WhirMerkleCache.replay step start q).truthful w
  have idem : view ∘ view = view := by funext o; cases o <;> rfl
  have fix : (logOf step start q w).map view = logOf step start q w := by
    simp only [logOf,WhirMerkleCache.past,WriterT.run_mk,List.map_append,List.map_map,idem,
      show view ∘ reveal w = reveal w from rfl]
  have h : Agrees w ((logOf step start q w).map view) := by rw [fix]; exact truth
  have eq := WhirPreludeCases.filled h
  rw [fix] at eq
  exact congrArg Prod.snd (replay_of_same (replay step start q select) w _
    (fun c m => eq c (subset step start q select w m)))

theorem restore (w : World) :
    record step start q select (tape (record step start q select w)) = record step start q select w := by
  have idem : view ∘ view = view := by funext o; cases o <;> rfl
  have fix : (record step start q select w).map view = record step start q select w := by
    simp only [record,trace,WriterT.run_mk,List.map_append,List.map_map,idem,
      show view ∘ reveal w = reveal w from rfl]
  have h : Agrees w ((record step start q select w).map view) := by
    rw [fix]
    exact (replay step start q select).truthful w
  have eq := WhirPreludeCases.filled h
  rw [fix] at eq
  exact congrArg Prod.snd (replay_of_same (replay step start q select) w _ eq)

theorem cell_eq (l : List Observation) (mem : l ∈ records step start q select) :
    cell l = {w | record step start q select w = l} := by
  obtain ⟨log,_,rfl⟩ := Finset.mem_image.mp mem
  let w := tape log
  have h := fiber_eq_assignment (replay step start q select) (tape (record step start q select w))
  change _ = assignment (footprint (record step start q select (tape (record step start q select w)))) _ at h
  rw [restore] at h
  change cell (record step start q select w) = _
  rw [cell,← h]
  ext z
  change (trace step start q select z).run = _ ↔ _
  rw [Prod.ext_iff]
  change (() = () ∧ record step start q select z =
    record step start q select (tape (record step start q select w))) ↔ _
  rw [restore,eq_self,true_and]; rfl

theorem only_stream (l : List Observation) (mem : l ∈ records step start q select)
    (c : Coordinate) (hc : c ∈ footprint l) : ∃ x, c = .inl x := by
  obtain ⟨log,_,rfl⟩ := Finset.mem_image.mp mem
  exact WhirExtractionReplay.stream_only step start q _ (WhirPacketMass.present _ _ _ (tape log))
    c (subset step start q select _ hc)

/-- Exact completion criterion, excluding coordinates in the primary log. -/
theorem added (w : World) (x : Input) (i : ℕ)
    (fresh : .inl (x,i) ∉ footprint ((history step q start w).2.map view)) :
    .inl (x,i) ∈ footprint (record step start q select w) ↔
      i < 64 ∧ seen step x q start w = true ∧ needed step start q select w x := by
  constructor
  · intro h
    obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp h
    rcases List.mem_append.mp (List.mem_toFinset.mp ho) with actual | extra
    · exact (fresh (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr actual,hc⟩)).elim
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp extra
    obtain ⟨j,bound,eq⟩ := Finset.mem_image.mp hc
    have key : y = x := congrArg Prod.fst (Sum.inl.inj eq)
    have pos : 0 + j = i := congrArg Prod.snd (Sum.inl.inj eq)
    subst y i
    obtain ⟨mem,req⟩ := List.mem_filter.mp hy
    exact ⟨by simpa [bytes] using bound,(mem_keys _ _).mp (List.mem_dedup.mp mem),
      of_decide_eq_true req⟩
  · rintro ⟨small,yes,req⟩
    refine Finset.mem_biUnion.mpr ⟨reveal w x,List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_dedup.mpr ((mem_keys _ _).mpr yes),
        decide_eq_true req⟩,rfl⟩)),?_⟩
    exact Finset.mem_image.mpr ⟨i,by simpa [bytes] using small,by simp⟩

/-- A key first exposed after the cutoff contributes no auxiliary completion. -/
theorem late (w : World) (x : Input) (i : ℕ) (other : ¬ (select (history step q start w).1).final x)
    (unseen : seen step x (window step start q select w) start w = false)
    (m : .inl (x,i) ∈ footprint (record step start q select w)) :
    .inl (x,i) ∈ footprint ((history step q start w).2.map view) := by
  by_contra no
  have h := ((added step start q select w x i no).mp m).2.2
  simp [needed,other,unseen] at h

/-- For keys outside the cache encodings only the bytes actually read matter. -/
theorem outside (w : World) (x : Input) (no : ¬ needed step start q select w x) (i : ℕ)
    (m : .inl (x,i) ∈ footprint (record step start q select w)) :
    .inl (x,i) ∈ footprint ((history step q start w).2.map view) := by
  by_contra fresh
  exact no ((added step start q select w x i fresh).mp m).2.2

/-- Coverage may come from several overlapping reads. -/
def covered (w : World) :=
  ∀ x, seen step x q start w = true → needed step start q select w x →
    ∀ i < 64, .inl (x,i) ∈ footprint ((history step q start w).2.map view)

theorem covered_iff (w : World) : covered step start q select w ↔
    footprint (record step start q select w) = footprint ((history step q start w).2.map view) := by
  have sub : footprint ((history step q start w).2.map view) ⊆
      footprint (record step start q select w) := by
    intro c h
    obtain ⟨o,ho,m⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp ho)),m⟩
  constructor
  · intro h
    refine Finset.Subset.antisymm ?_ sub
    intro c m
    obtain ⟨⟨x,i⟩,rfl⟩ := only_stream step start q select _ (present step start q select w) c m
    by_contra no
    obtain ⟨small,yes,req⟩ := (added step start q select w x i no).mp m
    exact no (h x yes req i small)
  · intro eq x yes req i small
    by_contra no
    exact no (eq ▸ (added step start q select w x i no).mpr ⟨small,yes,req⟩)

theorem primary (h : covered step start q select u)
    (same : ∀ c ∈ footprint ((history step q start u).2.map view), v c = u c) :
    record step start q select v = record step start q select u := by
  rw [← (covered_iff step start q select u).mp h] at same
  exact congrArg Prod.snd (replay_of_same (replay step start q select) u v same)


open WhirLoggedColumns (relevant)
open WhirDigestFinish (entry missing full)

theorem branch_relevant {depth : ℕ} {x : Input} (h : branch depth x) : relevant x := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact .inl ⟨WhirMultiProof.node_length _ _ _,by simp [WhirMultiProof.node,List.IsPrefix]⟩

theorem encoded_relevant {ctx : Digest} {r : ℕ} {x : Input} (h : encoded ctx r x) :
    relevant x := by
  obtain ⟨_,_,rfl⟩ := h
  exact .inr (.inl (by simp [column,List.IsPrefix,List.append_assoc]))

theorem table_relevant {g r : ℕ} {G : Groups g r} {x : Input} (h : table G x) :
    relevant x := by
  obtain ⟨t,h⟩ := h
  rcases h with ⟨d,rfl⟩ | h
  · unfold WhirLiftCache.bound
    split
    · exact .inr (.inr (.inl (by simp [WhirLiftCache.single,WhirLiftCache.prefixBytes,
        List.IsPrefix,List.append_assoc])))
    · exact .inr (.inr (.inr (by simp [WhirLiftCache.group,WhirLiftCache.prefixBytes,
        List.IsPrefix,List.append_assoc])))
  exact encoded_relevant h

theorem final_relevant {gl gr rl rr : ℕ} {left : Groups gl rl} {right : Groups gr rr}
    {lc rc : Digest} {x : Input} (h : finalKeys left right lc rc x) : relevant x := by
  rcases h with h | h | h | h | h
  · exact branch_relevant h
  · exact table_relevant h
  · exact table_relevant h
  · exact encoded_relevant h
  · exact encoded_relevant h

def finished (w : World) :=
  let obs := (history step q start w).2
  (obs ++ (missing obs).map (entry w)).map view

/-- The actual completion procedure supplies every byte of every
exposed input selected by the column monitor. -/
theorem fetched (w : World) (x : Input) (yes : seen step x q start w = true)
    (rel : relevant x) (i : ℕ) (small : i < 64) :
    .inl (x,i) ∈ footprint (finished step start q w) := by
  let obs := (history step q start w).2
  have found : ∃ bs, Observation.output x 0 bs ∈ finished step start q w ∧ bs.length = 64 := by
    by_cases h : full obs x
    · obtain ⟨bs,m,len⟩ := h
      exact ⟨bs,by rw [finished,List.map_append]; exact List.mem_append_left _ m,len⟩
    have m : x ∈ missing obs := List.mem_filter.mpr
      ⟨List.mem_dedup.mpr ((mem_keys _ _).mpr yes),decide_eq_true ⟨rel,h⟩⟩
    refine ⟨bytes w x 0 64,?_,by simp [bytes]⟩
    rw [finished,List.map_append]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨entry w x,List.mem_map_of_mem m,rfl⟩)
  obtain ⟨bs,m,len⟩ := found
  exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr m,Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr (len.symm ▸ small),by simp⟩⟩

def earlyCovered (w : World) :=
  ∀ x, ¬ relevant x → auxiliary (select (history step q start w).1).ctx x →
    seen step x (window step start q select w) start w = true →
    ∀ i < 64, .inl (x,i) ∈ footprint ((history step q start w).2.map view)

theorem finished_iff (w : World)
    (valid : ∀ x, (select (history step q start w).1).final x → relevant x) :
    footprint (record step start q select w) ⊆ footprint (finished step start q w) ↔
      earlyCovered step start q select w := by
  constructor
  · intro sub x no aux seenEarly i small
    by_contra absent
    have le : window step start q select w ≤ q := by unfold window before; apply cut_le
    have m := sub ((added step start q select w x i absent).mpr
      ⟨small,prefix_seen step start le w x seenEarly,.inr ⟨.inr aux,seenEarly⟩⟩)
    obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp m
    have obs := List.mem_toFinset.mp ho
    rw [finished,List.map_append] at obs
    rcases List.mem_append.mp obs with before | after
    · exact absent (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr before,hc⟩)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp after
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hc
    have key : y = x := congrArg Prod.fst (Sum.inl.inj eq)
    subst y
    exact no (of_decide_eq_true (List.mem_filter.mp hy).2).1
  · intro early c m
    obtain ⟨⟨x,i⟩,rfl⟩ := only_stream step start q select _ (present step start q select w) c m
    by_cases actual : .inl (x,i) ∈ footprint ((history step q start w).2.map view)
    · obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp actual
      rw [finished,List.map_append]
      exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp ho)),hc⟩
    obtain ⟨small,yes,need⟩ := (added step start q select w x i actual).mp m
    apply fetched step start q w x yes _ i small
    rcases need with h | ⟨h | h,seenEarly⟩
    · exact valid x h
    · exact branch_relevant h
    · by_contra no
      exact actual (early x no h seenEarly i small)

theorem disjoint (ls : Finset (List Observation)) (sub : ls ⊆ records step start q select) :
    Set.PairwiseDisjoint ↑ls cell := by
  intro i hi j hj ne
  change Disjoint (cell i) (cell j)
  rw [cell_eq step start q select _ (sub hi),cell_eq step start q select _ (sub hj)]
  exact Set.disjoint_left.mpr fun _ a b' => ne (Eq.trans (Eq.symm a) b')

theorem mass (μ : Measure World) (event : Set World)
    (det : ∀ a b', record step start q select a = record step start q select b' → a ∈ event → b' ∈ event) :
    μ event = ∑ log ∈ (records step start q select).filter (fun log => tape log ∈ event), μ (cell log) := by
  let ls := (records step start q select).filter (fun log => tape log ∈ event)
  have cover : event = ⋃ log ∈ ls, cell log := by
    ext w
    constructor
    · intro hw
      have mem := present step start q select w
      refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
        ⟨mem,det _ _ (restore step start q select w).symm hw⟩,?_⟩
      rw [cell_eq _ _ _ _ _ mem]
      exact rfl
    · intro hw
      obtain ⟨log,mem,incl⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨hl,good⟩ := Finset.mem_filter.mp mem
      rw [cell_eq _ _ _ _ _ hl] at incl
      change record step start q select w = log at incl
      rw [← incl] at good
      exact det _ _ (restore step start q select w) good
  have dis := disjoint step start q select ls (Finset.filter_subset _ _)
  exact (congrArg μ cover).trans (measure_biUnion_finset dis fun _ _ => assignment_measurable _ _)

/-- A one-sided likelihood estimate only on a superset of the event
suffices. Arbitrary probability shifts outside it have no cost. -/
theorem restricted (μ : Measure World) (event keep : Set World) (ρ : ENNReal)
    (det : ∀ a b', record step start q select a = record step start q select b' → a ∈ event → b' ∈ event)
    (sub : event ⊆ keep) :
    μ event ≤ ρ * law event +
      ∑ log ∈ (records step start q select).filter (fun log => tape log ∈ keep),
        (μ (cell log) - ρ * weight log) := by
  rw [mass step start q select μ event det,mass step start q select law event det,Finset.mul_sum]
  have ideal (l) : law (cell l) = weight l := assignment_mass _ _
  simp only [ideal]
  let ls := (records step start q select).filter (fun log => tape log ∈ event)
  calc
    _ ≤ ∑ log ∈ ls, (ρ * weight log + (μ (cell log) - ρ * weight log)) := by
      apply Finset.sum_le_sum
      intro log _
      rw [add_comm]
      exact le_tsub_add
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum_of_subset
      intro log h
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem,sub hit⟩



theorem coarser (a b : World)
    (eq : (WhirMerkleCache.past step start q a).run = (WhirMerkleCache.past step start q b).run) :
    record step start q select a = record step start q select b := by
  have h := fiber_eq_assignment (WhirMerkleCache.replay step start q) b
  have mem : a ∈ assignment (footprint (logOf step start q b)) b := by
    unfold logOf
    rw [← h]
    exact eq
  exact congrArg Prod.snd (replay_of_same (replay step start q select) b a
    (fun c hc => mem c (subset step start q select b hc)))

/-- Removing unnecessary completions never increases the one-sided likelihood cost.
Take the event consisting of exactly the records with a positive excess. -/
theorem shrink (μ : Measure World) (keep : Set World)
    (det : ∀ a b, record step start q select a = record step start q select b → a ∈ keep → b ∈ keep)
    (ρ : ENNReal) (finite : ρ ≠ ⊤) :
    (∑ l ∈ (records step start q select).filter (fun l => tape l ∈ keep),
      (μ (cell l) - ρ * weight l)) ≤
    ∑ l ∈ (logs step start q).filter (fun l => tape l ∈ keep),
      (μ (cell l) - ρ * weight l) := by
  let ls := (records step start q select).filter (fun l => tape l ∈ keep)
  let ds := ls.filter (fun l => ρ * weight l ≤ μ (cell l))
  let ev := {w | record step start q select w ∈ ds}
  have sub : ds ⊆ records step start q select := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have stableEv : ∀ a b, record step start q select a = record step start q select b → a ∈ ev → b ∈ ev :=
    fun _ _ e h => show _ ∈ ds from e ▸ (show _ ∈ ds from h)
  have cover : ev ⊆ keep := by
    intro w hw
    exact det _ _ (restore step start q select w)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have price := WhirExtractionReplay.restricted step start q μ ev keep ρ
    (fun a b h => stableEv a b (coarser step start q select a b h)) cover
  have sum (ν : Measure World) : ν ev = ∑ l ∈ ds, ν (cell l) := by
    rw [mass step start q select ν ev stableEv]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext l
    refine Iff.trans (@Finset.mem_filter _ (fun t => tape t ∈ ev)
      (fun t => Classical.propDecidable (tape t ∈ ev)) _ l) ?_
    by_cases h : l ∈ records step start q select
    · obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp h
      rw [and_iff_right (present step start q select _)]
      exact iff_of_eq (congrArg (fun t => t ∈ ds) (restore step start q select _))
    · exact iff_of_false (fun p => h p.1) (fun p => h (sub p))
  have restrictSum :
      (∑ l ∈ ls, (μ (cell l) - ρ * weight l)) =
      ∑ l ∈ ds, (μ (cell l) - ρ * weight l) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hl no
    exact tsub_eq_zero_of_le (le_of_not_ge (fun e => no (Finset.mem_filter.mpr ⟨hl,e⟩)))
  rw [restrictSum]
  apply (ENNReal.add_le_add_iff_left (show ρ * law ev ≠ ⊤ by finiteness)).mp
  refine le_trans ?_ price
  rw [sum law,sum μ,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  rw [cell,assignment_mass]
  exact (add_tsub_cancel_of_le (Finset.mem_filter.mp hl).2).le

theorem byte_bound (μ : Measure World) [IsProbabilityMeasure μ]
    (event : Set World) (det : ∀ a v, record step start q select a = record step start q select v →
      a ∈ event → v ∈ event)
    (keep : Finset (List Observation))
    (incl : ∀ l ∈ records step start q select, tape l ∈ event → l ∈ keep)
    (cap : ENNReal) (bound : law event ≤ cap) :
    μ event ≤ cap + WhirByteTransfer.loss μ keep cap := by
  let ds := (records step start q select).filter (fun l => tape l ∈ event)
  rw [mass step start q select μ event det]
  rw [mass step start q select law event det] at bound
  have sub : ds ⊆ records step start q select := Finset.filter_subset _ _
  have cov : ds ⊆ keep := fun l hl => incl l (sub hl) (Finset.mem_filter.mp hl).2
  have ideal (l) : law (cell l) = weight l := assignment_mass _ _
  simp only [ideal] at bound
  exact WhirByteTransfer.sum_bound ds μ (disjoint step start q select ds sub) keep cov cap bound

open WhirPointwiseAudit (failure Accepts)
open WhirExtractionReplay (core)

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def active {S : Type} {k : ℕ} (rl rr : ℕ) :
    S ⊕ Option (WhirForkVerifier.Result k) → Scope :=
  if h : 0 < gl ∧ 0 < gr then
    eta d ctx (groups left rl h.1) (groups right rr h.2) lc rc
  else fun _ => ⟨ctx,[],fun _ => False⟩

theorem accept_stable (a b : World)
    (same : record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) a =
      record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) b)
    (par : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc a par p o) :
    Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc b par p o := by
  obtain ⟨lp,rp,ok,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 d budget fuel attempts
    mode reg ctx left right x y lc rc a _).mp accept
  have both : 0 < gl ∧ 0 < gr := ⟨lp,rp⟩
  rw [core,dite_eq_left both,active,dite_eq_left both] at same
  have hrun (w : World) := WhirFinishedAudit.run_eq l z pow18 d budget fuel attempts mode reg ctx
    (groups left rl lp) (groups right rr rp) x y lc rc (payload left rl lp) (payload right rr rp) w
  dsimp only at hrun
  refine (WhirInputAudit.accepted l z pow18 d budget fuel attempts
      mode reg ctx left right x y lc rc b _).mpr ⟨lp,rp,?_,hl,hr⟩
  unfold WhirInputAudit.base at ok ⊢
  rw [hrun] at ok ⊢
  have release := WhirWireAudit.release_iff l z pow18 d budget fuel attempts mode reg ctx
      (groups left rl lp) (groups right rr rp) x y lc rc (payload left rl lp) (payload right rr rp)
  obtain ⟨hist,mem⟩ := stable _ _ _ _ (le_refl budget) same
  obtain ⟨hit,bound⟩ := (release a par p o).mp ok
  exact (release b par p o).mpr ⟨hist ▸ hit,
      (binding_eq (pr := d) l z reg _ _ lc rc _ _ par (fun x h =>
        mem x (.inl (by rw [← hist,hit]; exact h)))).mp bound⟩

theorem failure_stable (a b : World)
    (same : record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) a =
      record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) b)
    (h : a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) :
    b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  obtain ⟨par,p,o,accept,miss⟩ := h
  obtain ⟨lp,rp,_,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 d budget fuel attempts
    mode reg ctx left right x y lc rc a _).mp accept
  refine ⟨par,p,o,accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    a b same par p o accept,?_⟩
  have both : 0 < gl ∧ 0 < gr := ⟨lp,rp⟩
  rw [core,dite_eq_left both,active,dite_eq_left both] at same
  rintro ⟨_,_,report⟩
  have hit := (WhirPointwiseAudit.deterministic l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc a par p o accept).2.2.1
  exact miss ⟨hl,hr,(report_eq l z pow18 reg ctx _ _ _ same par p o hit).mpr report⟩

theorem primary_iff (a b : World)
    (h : covered (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) a)
    (same : ∀ c ∈ footprint ((history (WhirRepresentative.step k) budget
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) a).2.map view),
        b c = a c) :
    (∀ par p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc a par p o ↔
      Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc b par p o) ∧
    (a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ↔
      b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) := by
  have eq := primary _ _ _ _ h same
  have acc := accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  have bad := failure_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  exact ⟨fun par p o => ⟨acc a b eq.symm par p o,acc b a eq par p o⟩,
    bad a b eq.symm,bad b a eq⟩

omit [NeZero k] in
theorem active_valid {S : Type} {k : ℕ} (rl rr : ℕ) (r : S ⊕ Option (WhirForkVerifier.Result k)) :
    ∀ x, (active d ctx left right lc rc rl rr r).final x → relevant x := by
  intro key h
  unfold active at h
  split at h
  · rcases r with _ | (_ | ⟨par,p,o⟩)
    · exact False.elim h
    · exact False.elim h
    · exact final_relevant h
  · exact False.elim h

def observations (a : World) :=
  (OracleProgram.run (WhirInputAudit.verifier l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc) (shared a)).run.2.map view

theorem observations_eq (a : World) :
    observations l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc a =
    finished (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a := by
  unfold observations WhirInputAudit.verifier core
  split
  next h =>
    rw [WhirInputAudit.screened]
    unfold WhirInputAudit.base
    rw [WhirFinishedAudit.run_eq]
    rfl
  · cases budget <;> rfl

theorem verifier_iff (a b : World)
    (h : earlyCovered (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) a)
    (same : ∀ c ∈ footprint (observations l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc a), b c = a c) :
    (∀ par p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc a par p o ↔
      Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc b par p o) ∧
    (a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ↔
      b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) := by
  rw [observations_eq] at same
  have incl := (finished_iff _ _ _ _ a (active_valid d ctx left right lc rc rl rr _)).mpr h
  have eq := congrArg Prod.snd (replay_of_same (replay (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr)) a b (fun c m => same c (incl m)))
  have acc := accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  have bad := failure_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  exact ⟨fun par p o => ⟨acc a b eq.symm par p o,acc b a eq par p o⟩,
    bad a b eq.symm,bad b a eq⟩

def acceptedLogs := (records (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr)).filter
    (fun log => ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (tape log) a p o)

theorem improvement (μ : Measure World) (ρ : ENNReal) (finite : ρ ≠ ⊤) :
    (∑ log ∈ acceptedLogs l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell log) - ρ * weight log)) ≤
      ∑ log ∈ WhirExtractionReplay.acceptedLogs l z pow18 d budget fuel attempts mode reg ctx
        left right x y lc rc, (μ (cell log) - ρ * weight log) := by
  let keep : Set World := {w | ∃ a p o,
    Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o}
  refine shrink (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (active d ctx left right lc rc rl rr) μ keep ?_ ρ finite
  rintro a b same ⟨par,p,o,hit⟩
  exact ⟨par,p,o,accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    a b same par p o hit⟩

/-- The likelihood test uses ordinary acceptance, without consulting
the extraction witness or imposing any condition on rejected logs. -/
theorem transfer (μ : Measure World) (ρ : ENNReal)
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140) (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      ρ * (1 / 2^80) +
      ∑ log ∈ acceptedLogs l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell log) - ρ * weight log) := by
  let keep : Set World := {w | ∃ a p o,
    Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o}
  have sub : failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ⊆ keep := by
    rintro w ⟨a,p,o,h,_⟩
    exact ⟨a,p,o,h⟩
  exact (restricted _ _ _ _ μ _ keep ρ
    (failure_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) sub).trans
    (add_le_add (mul_le_mul_right (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr) ρ) le_rfl)

theorem byte_transfer (μ : Measure World) [IsProbabilityMeasure μ]
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^80 + WhirByteTransfer.loss μ (acceptedLogs l z pow18 d budget fuel attempts mode reg ctx
        left right x y lc rc) (1 / 2^80) := by
  refine byte_bound _ _ _ _ μ _ (failure_stable l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc) _ ?_ _ (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr)
  rintro log mem ⟨a,p,o,ok,_⟩
  exact Finset.mem_filter.mpr ⟨mem,a,p,o,ok⟩

end

end
end FormalProof4FHE.HasteBoots.WhirScopedReplay
