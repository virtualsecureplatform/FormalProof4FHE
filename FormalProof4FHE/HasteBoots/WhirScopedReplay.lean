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
open WhirLoggedColumns (relevant Agree)
open WhirPacketMass (logs weight logOf)
open WhirPreludeCases (tape)
open WhirSharedPath (pack)
open scoped Classical

def needed (x : Input) :=
  relevant x ∨ utf8 "WHB1" <+: x ∨ utf8 "WHG1" <+: x ∨
  TranscriptFrame.littleEndian 8 WhirMultiProof.boundTag.length ++ WhirMultiProof.boundTag <+: x

def Same (a b : Cache) := ∀ x, needed x → a x = b x

section
variable {a b : Cache} (same : Same a b)
include same

theorem columns : Agree a b := fun x h => same x (.inl h)

theorem descriptor (ctx root : Digest) : metadata ctx a root = metadata ctx b root := by
  have eq (p) := same (WhirMultiProof.bound ctx p)
    (.inr (.inr (.inr (by simp [WhirMultiProof.bound,List.IsPrefix,List.append_assoc]))))
  simp only [metadata,WhirMultiProof.resolve,eq]

theorem resolve_eq {P : Type} (enc : P → Input) (fallback : P) (root : Digest)
    (ok : ∀ p, needed (enc p)) :
    WhirMultiProof.resolve a enc fallback root = WhirMultiProof.resolve b enc fallback root := by
  have eq (p) := same _ (ok p)
  simp only [WhirMultiProof.resolve,eq]

theorem leaf (ctx root : Digest) (i m : ℕ) :
    word (fun j => plain ctx j (m := m) (n := 2^2)) 0 a root 15 i =
    word (fun j => plain ctx j (m := m) (n := 2^2)) 0 b root 15 i := by
  rw [word,word,WhirLoggedColumns.path (columns same)]
  apply resolve_eq same
  intro v
  unfold plain
  split
  · exact .inr (.inl (by simp [WhirMultiProof.header,List.IsPrefix,List.append_assoc]))
  · exact .inr (.inr (.inl (by simp [List.IsPrefix,List.append_assoc])))

theorem projected (ctx : Digest) (d : WhirMultiProof.Descriptor) (i : Fin (2^15)) (j : Fin (2^2)) :
    WhirBatchBridge.cell ctx (WhirBatchBridge.project a d) i j =
    WhirBatchBridge.cell ctx (WhirBatchBridge.project b d) i j := by
  unfold WhirBatchBridge.project
  split <;> simp only [WhirBatchBridge.cell,WhirMultiProof.GroupProof.data,leaf same]

theorem frame (inst : WhirSharedPath.Instance) (data : WhirBatchBridge.Data)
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
        leaf same]
  unfold WhirEtaBase.Packet.frame WhirEtaTransfer.grouped
  simp only [show (pack inst a data beta).ctx = inst.commitments.ctx from rfl,rows]
  rfl

end

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {u v : World}

def trace (w : World) : Execution Unit :=
  let obs := (history step q start w).2
  WriterT.mk ((),obs.map view ++ ((keys obs).dedup.filter (fun x => decide (needed x))).map (reveal w))

def record (w : World) := (trace step start q w).run.2

theorem replay : Replayable (trace step start q) := by
  constructor
  · intro w
    refine (agrees_append _ _ _).mpr ⟨truthful_view step start q w,?_⟩
    intro o h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp [Matches,reveal,bytes]
  · intro w z h
    simp only [trace,WriterT.run_mk,agrees_append] at *
    rw [history_eq step start q w z h.1]
    congr 2
    apply List.map_congr_left
    intro x hx
    simp only [reveal,bytes,reveal_eq w z x (h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩))]

theorem subset (w : World) : footprint (record step start q w) ⊆
    footprint (logOf step start q w) := by
  intro c h
  obtain ⟨o,m,mem⟩ := Finset.mem_biUnion.mp h
  refine Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr ?_,mem⟩
  rcases List.mem_append.mp (List.mem_toFinset.mp m) with left | right
  · exact List.mem_append_left _ left
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp right
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_dedup.mp (List.mem_filter.mp hx).1,rfl⟩)

theorem stable {j : ℕ} (le : j ≤ q) (eq : record step start q v = record step start q u) :
    history step j start v = history step j start u ∧ Same (cache step start j v) (cache step start j u) := by
  have h : Agrees v (record step start q v) := (replay step start q).truthful v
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

open WhirMerkleCache (cut cut_le exists_cut)

theorem stopped (eq : record step start q v = record step start q u)
    (stop : ℕ → ((S ⊕ R) × List Observation) → Prop) :
    cut step start stop q v = cut step start stop q u := by
  have aux (w z : World) (h : record step start q z = record step start q w) :
      cut step start stop q z ≤ cut step start stop q w := by
    apply Nat.find_min' (exists_cut step start stop q z)
    rw [(stable step start q (cut_le step start stop q w) h).1]
    exact Nat.find_spec (exists_cut step start stop q w)
  exact le_antisymm (aux u v eq) (aux v u eq.symm)

theorem prior (eq : record step start q v = record step start q u) (d : Digest) (tag pre : Input) :
    Same (WhirCacheAgreement.oldAt step start q d tag pre v)
      (WhirCacheAgreement.oldAt step start q d tag pre u) := by
  unfold WhirCacheAgreement.oldAt WhirStoppedCache.frozenCache WhirStoppedCache.before
  rw [stopped step start q eq]
  exact (stable step start q (cut_le _ _ _ _ _) eq).2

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
section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) [NeZero k]
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (lg : Digest → WhirLiftCache.Groups gl rl) (rg : Digest → WhirLiftCache.Groups gr rr)
    (run : WhirForkExecution.Check (WhirForkVerifier.Result k))

open WhirForkVerifier (Wire Output)
open WhirAuxFork (Parent)

variable {q : ℕ}

theorem report_eq
    (eq : record (WhirRepresentative.step k) run q v =
      record (WhirRepresentative.step k) run q u)
    (a : Parent) (p : Wire k) (o : Output k) :
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run v a p o ↔
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run u a p o := by
  obtain ⟨hist,mem⟩ := stable _ _ _ (le_refl q) eq
  unfold ExtractionReport
  dsimp only
  have old := prior _ _ _ eq pr WhirSharedSumcheck.etaTag o.preEta
  erw [frame old]
  simp only [descriptor old,WhirLiftFreeze.Result,WhirAddressIdentity.Proven,
    WhirExtractionReplay.located_iff hist,WhirLoggedColumns.rows (columns mem)]
  rfl

end


open WhirExtractionReplay (cell)
def records := (logs step start q).image (fun l => record step start q (tape l))

theorem present (w : World) : record step start q w ∈ records step start q := by
  refine Finset.mem_image.mpr ⟨_,WhirPacketMass.present step start q w,?_⟩
  have truth := (WhirMerkleCache.replay step start q).truthful w
  have idem : view ∘ view = view := by funext o; cases o <;> rfl
  have fix : (logOf step start q w).map view = logOf step start q w := by
    simp only [logOf,WhirMerkleCache.past,WriterT.run_mk,List.map_append,List.map_map,idem,
      show view ∘ reveal w = reveal w from rfl]
  have h : Agrees w ((logOf step start q w).map view) := by rw [fix]; exact truth
  have eq := WhirPreludeCases.filled h
  rw [fix] at eq
  exact congrArg Prod.snd (replay_of_same (replay step start q) w _
    (fun c m => eq c (subset step start q w m)))

theorem restore (w : World) :
    record step start q (tape (record step start q w)) = record step start q w := by
  have idem : view ∘ view = view := by funext o; cases o <;> rfl
  have fix : (record step start q w).map view = record step start q w := by
    simp only [record,trace,WriterT.run_mk,List.map_append,List.map_map,idem,
      show view ∘ reveal w = reveal w from rfl]
  have h : Agrees w ((record step start q w).map view) := by
    rw [fix]
    exact (replay step start q).truthful w
  have eq := WhirPreludeCases.filled h
  rw [fix] at eq
  exact congrArg Prod.snd (replay_of_same (replay step start q) w _ eq)

theorem cell_eq (l : List Observation) (mem : l ∈ records step start q) :
    cell l = {w | record step start q w = l} := by
  obtain ⟨log,_,rfl⟩ := Finset.mem_image.mp mem
  let w := tape log
  have h := fiber_eq_assignment (replay step start q) (tape (record step start q w))
  change _ = assignment (footprint (record step start q (tape (record step start q w)))) _ at h
  rw [restore] at h
  change cell (record step start q w) = _
  rw [cell,← h]
  ext z
  change (trace step start q z).run = _ ↔ _
  rw [Prod.ext_iff]
  change (() = () ∧ record step start q z = record step start q (tape (record step start q w))) ↔ _
  rw [restore,eq_self,true_and]; rfl


theorem only_stream (l : List Observation) (mem : l ∈ records step start q)
    (c : Coordinate) (hc : c ∈ footprint l) : ∃ x, c = .inl x := by
  obtain ⟨log,_,rfl⟩ := Finset.mem_image.mp mem
  exact WhirExtractionReplay.stream_only step start q _ (WhirPacketMass.present _ _ _ (tape log))
    c (subset step start q _ hc)

/-- For keys outside the cache encodings only the bytes actually read matter. -/
theorem outside (w : World) (x : Input) (no : ¬ needed x) (i : ℕ)
    (m : .inl (x,i) ∈ footprint (record step start q w)) :
    .inl (x,i) ∈ footprint ((history step q start w).2.map view) := by
  obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp m
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with actual | extra
  · exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr actual,hc⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp extra
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hc
  have key : y = x := congrArg Prod.fst (Sum.inl.inj eq)
  subst y
  exact (no (of_decide_eq_true (List.mem_filter.mp hy).2)).elim

theorem disjoint (ls : Finset (List Observation)) (sub : ls ⊆ records step start q) :
    Set.PairwiseDisjoint ↑ls cell := by
  intro i hi j hj ne
  change Disjoint (cell i) (cell j)
  rw [cell_eq step start q _ (sub hi),cell_eq step start q _ (sub hj)]
  exact Set.disjoint_left.mpr fun _ a b' => ne (Eq.trans (Eq.symm a) b')
theorem mass (μ : Measure World) (event : Set World)
    (det : ∀ a b', record step start q a = record step start q b' → a ∈ event → b' ∈ event) :
    μ event = ∑ log ∈ (records step start q).filter (fun log => tape log ∈ event), μ (cell log) := by
  let ls := (records step start q).filter (fun log => tape log ∈ event)
  have cover : event = ⋃ log ∈ ls, cell log := by
    ext w
    constructor
    · intro hw
      have mem := present step start q w
      refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
        ⟨mem,det _ _ (restore step start q w).symm hw⟩,?_⟩
      rw [cell_eq _ _ _ _ mem]
      exact rfl
    · intro hw
      obtain ⟨log,mem,incl⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨hl,good⟩ := Finset.mem_filter.mp mem
      rw [cell_eq _ _ _ _ hl] at incl
      change record step start q w = log at incl
      rw [← incl] at good
      exact det _ _ (restore step start q w) good
  have dis := disjoint step start q ls (Finset.filter_subset _ _)
  exact (congrArg μ cover).trans (measure_biUnion_finset dis fun _ _ => assignment_measurable _ _)

/-- A one-sided likelihood estimate only on a superset of the event
suffices. Arbitrary probability shifts outside it have no cost. -/
theorem restricted (μ : Measure World) (event keep : Set World) (ρ : ENNReal)
    (det : ∀ a b', record step start q a = record step start q b' → a ∈ event → b' ∈ event)
    (sub : event ⊆ keep) :
    μ event ≤ ρ * law event +
      ∑ log ∈ (records step start q).filter (fun log => tape log ∈ keep),
        (μ (cell log) - ρ * weight log) := by
  rw [mass step start q μ event det,mass step start q law event det,Finset.mul_sum]
  have ideal (l) : law (cell l) = weight l := assignment_mass _ _
  simp only [ideal]
  let ls := (records step start q).filter (fun log => tape log ∈ event)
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
    record step start q a = record step start q b := by
  have h := fiber_eq_assignment (WhirMerkleCache.replay step start q) b
  have mem : a ∈ assignment (footprint (logOf step start q b)) b := by
    unfold logOf
    rw [← h]
    exact eq
  exact congrArg Prod.snd (replay_of_same (replay step start q) b a
    (fun c hc => mem c (subset step start q b hc)))

/-- Removing unnecessary completions never increases the one-sided likelihood cost.
Take the event consisting of exactly the records with a positive excess. -/
theorem shrink (μ : Measure World) (keep : Set World)
    (det : ∀ a b, record step start q a = record step start q b → a ∈ keep → b ∈ keep)
    (ρ : ENNReal) (finite : ρ ≠ ⊤) :
    (∑ l ∈ (records step start q).filter (fun l => tape l ∈ keep),
      (μ (cell l) - ρ * weight l)) ≤
    ∑ l ∈ (logs step start q).filter (fun l => tape l ∈ keep),
      (μ (cell l) - ρ * weight l) := by
  let ls := (records step start q).filter (fun l => tape l ∈ keep)
  let ds := ls.filter (fun l => ρ * weight l ≤ μ (cell l))
  let ev := {w | record step start q w ∈ ds}
  have sub : ds ⊆ records step start q := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have stableEv : ∀ a b, record step start q a = record step start q b → a ∈ ev → b ∈ ev :=
    fun _ _ e h => show _ ∈ ds from e ▸ (show _ ∈ ds from h)
  have cover : ev ⊆ keep := by
    intro w hw
    exact det _ _ (restore step start q w)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have price := WhirExtractionReplay.restricted step start q μ ev keep ρ
    (fun a b h => stableEv a b (coarser step start q a b h)) cover
  have sum (ν : Measure World) : ν ev = ∑ l ∈ ds, ν (cell l) := by
    rw [mass step start q ν ev stableEv]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext l
    refine Iff.trans (@Finset.mem_filter _ (fun t => tape t ∈ ev)
      (fun t => Classical.propDecidable (tape t ∈ ev)) _ l) ?_
    by_cases h : l ∈ records step start q
    · obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp h
      rw [and_iff_right (present step start q _)]
      exact iff_of_eq (congrArg (fun t => t ∈ ds) (restore step start q _))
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
    (event : Set World) (det : ∀ a v, record step start q a = record step start q v →
      a ∈ event → v ∈ event)
    (keep : Finset (List Observation))
    (incl : ∀ l ∈ records step start q, tape l ∈ event → l ∈ keep)
    (cap : ENNReal) (bound : law event ≤ cap) :
    μ event ≤ cap + WhirByteTransfer.loss μ keep cap := by
  let ds := (records step start q).filter (fun l => tape l ∈ event)
  rw [mass step start q μ event det]
  rw [mass step start q law event det] at bound
  have sub : ds ⊆ records step start q := Finset.filter_subset _ _
  have cov : ds ⊆ keep := fun l hl => incl l (sub hl) (Finset.mem_filter.mp hl).2
  have ideal (l) : law (cell l) = weight l := assignment_mass _ _
  simp only [ideal] at bound
  exact WhirByteTransfer.sum_bound ds μ (disjoint step start q ds sub) keep cov cap bound

open WhirPointwiseAudit (failure Accepts)
open WhirExtractionReplay (core)

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

theorem accept_stable (a b : World)
    (same : record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a =
      record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget b)
    (par : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc a par p o) :
    Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc b par p o := by
  obtain ⟨lp,rp,ok,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 d budget fuel attempts
    mode reg ctx left right x y lc rc a _).mp accept
  rw [core, dite_eq_left (show 0 < gl ∧ 0 < gr from ⟨lp,rp⟩)] at same
  have hrun (w : World) := WhirFinishedAudit.run_eq l z pow18 d budget fuel attempts mode reg ctx
    (groups left rl lp) (groups right rr rp) x y lc rc (payload left rl lp) (payload right rr rp) w
  dsimp only at hrun
  refine (WhirInputAudit.accepted l z pow18 d budget fuel attempts
      mode reg ctx left right x y lc rc b _).mpr ⟨lp,rp,?_,hl,hr⟩
  unfold WhirInputAudit.base at ok ⊢
  rw [hrun] at ok ⊢
  have release := WhirWireAudit.release_iff l z pow18 d budget fuel attempts mode reg ctx
      (groups left rl lp) (groups right rr rp) x y lc rc (payload left rl lp) (payload right rr rp)
  obtain ⟨hist,mem⟩ := stable _ _ _ (le_refl budget) same
  obtain ⟨hit,bound⟩ := (release a par p o).mp ok
  exact (release b par p o).mpr ⟨hist ▸ hit,
      (WhirLoggedAudit.binding_iff l z d reg _ _ lc rc _ _ par (columns mem)).mp bound⟩

theorem failure_stable (a b : World)
    (same : record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a =
      record (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget b)
    (h : a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) :
    b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  obtain ⟨par,p,o,accept,miss⟩ := h
  obtain ⟨lp,rp,_,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 d budget fuel attempts
    mode reg ctx left right x y lc rc a _).mp accept
  refine ⟨par,p,o,accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    a b same par p o accept,?_⟩
  rw [core, dite_eq_left (show 0 < gl ∧ 0 < gr from ⟨lp,rp⟩)] at same
  rintro ⟨_,_,report⟩
  exact miss ⟨hl,hr,(report_eq l z pow18 reg ctx _ _ _ same par p o).mpr report⟩

def acceptedLogs := (records (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget).filter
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
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget μ keep ?_ ρ finite
  rintro a b same ⟨par,p,o,hit⟩
  exact ⟨par,p,o,accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    a b same par p o hit⟩

/-- The likelihood test uses ordinary acceptance, without consulting
the extraction witness or imposing any condition on rejected logs. -/
theorem transfer (μ : Measure World) (ρ : ENNReal)
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^101) (fl : (planAt l d).Fits) (fr : (planAt z d).Fits) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      ρ * (1 / 2^80) +
      ∑ log ∈ acceptedLogs l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell log) - ρ * weight log) := by
  let keep : Set World := {w | ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o}
  have sub : failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ⊆ keep := by
    rintro w ⟨a,p,o,h,_⟩
    exact ⟨a,p,o,h⟩
  exact (restricted _ _ _ μ _ keep ρ (failure_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) sub).trans
    (add_le_add (mul_le_mul_right (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr) ρ) le_rfl)

theorem byte_transfer (μ : Measure World) [IsProbabilityMeasure μ]
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^101)
    (fl : (planAt l d).Fits) (fr : (planAt z d).Fits) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^80 + WhirByteTransfer.loss μ (acceptedLogs l z pow18 d budget fuel attempts mode reg ctx
        left right x y lc rc) (1 / 2^80) := by
  refine byte_bound _ _ _ μ _ (failure_stable l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc) _ ?_ _ (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr)
  rintro log mem ⟨a,p,o,ok,_⟩
  exact Finset.mem_filter.mpr ⟨mem,a,p,o,ok⟩

end

end
end FormalProof4FHE.HasteBoots.WhirScopedReplay
