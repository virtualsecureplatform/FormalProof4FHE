module
public import FormalProof4FHE.HasteBoots.WhirRoundState
public import FormalProof4FHE.HasteBoots.OracleMachineExposure
public import FormalProof4FHE.HasteBoots.OracleHistoryCharge

@[expose] public section

/-! Prefix accounting for the native causal machine. The label on suspended
states is protocol specific. Terminal labels are the actual Boolean decision.
The counting condition below concerns only reachable nonterminal steps. -/
namespace FormalProof4FHE.HasteBoots.WhirMachinePrefixes
open MeasureTheory InputIndexedOracle WhirRoundState OracleHistoryCharge
open WhirZkAndMachine LiftWhirAndGkr WhirParameters

noncomputable section
variable {S Tape : Type} (step : S → OracleMachine.Command S Bool)

abbrev past (s : S) (i : ℕ) := OracleProgram.run (OracleMachine.take step i s)
abbrev next (r : S ⊕ Bool) := OracleProgram.run (OracleMachine.resume step 1 r)

theorem advance (s : S) (i : ℕ) (w : World) :
    (past step s (i+1) w).run.1 =
      (next step (past step s i w).run.1 w).run.1 := by
  unfold past next
  rw [OracleMachine.take_resume, OracleProgram.run_bind, ObservationReplay.run_bind]

def requested (r : S ⊕ Bool) : Finset Coordinate :=
  ObservationReplay.footprint (next step r (fun _ => 0)).run.2

/-- The next request may depend on the entire prefix. Its footprint does
not depend on the response, even for a read overlapping an earlier one. -/
theorem requested_eq (r : S ⊕ Bool) (w : World) :
    ObservationReplay.footprint (next step r w).run.2 = requested step r := by
  cases r with
  | inr b => rfl
  | inl s =>
    have zero (z : S) (v : World) :
        (OracleProgram.run (OracleMachine.take step 0 z) v).run.2 = [] := by
      rw [OracleMachine.take]
      cases step z <;> rfl
    unfold requested next
    rw [OracleMachine.resume, OracleMachine.take]
    cases step s <;>
      simp only [OracleProgram.run, ObservationReplay.run_bind, zero, List.append_nil]
    · change ObservationReplay.footprint [.output _ _ (bytes w _ _ _)] =
        ObservationReplay.footprint [.output _ _ (bytes _ _ _ _)]
      simp [ObservationReplay.footprint, ObservationReplay.coordinates, bytes_length]
    · rfl

def label (good : S → Prop) : S ⊕ Bool → Prop
  | .inl s => good s
  | .inr b => b = true

def fresh (r : S ⊕ Bool) (log : List NativeTranscript.Observation) :=
  requested step r \ ObservationReplay.footprint log

def patch (w : World) (f : Finset Coordinate) (a : ↥f → Byte) : World :=
  fun c => if h : c ∈ f then a ⟨c, h⟩ else w c

def answers (good : S → Prop) (r : S ⊕ Bool) (log : List NativeTranscript.Observation)
    (w : World) : Finset (↥(fresh step r log) → Byte) := by
  classical
  exact Finset.univ.filter fun a =>
    label good (next step r (patch w (fresh step r log) a)).run.1

theorem replay_next (r : S ⊕ Bool) (log : List NativeTranscript.Observation)
    (w v : World) (hv : v ∈ assignment (ObservationReplay.footprint log) w) :
    (next step r (patch w (fresh step r log) (fun c => v c.val))).run =
      (next step r v).run := by
  apply ObservationReplay.replay_of_same (OracleProgram.run_replay _)
  rw [requested_eq]
  intro c hc
  by_cases h : c ∈ ObservationReplay.footprint log
  · simp [patch, fresh, h, hv c h]
  · simp [patch, fresh, hc, h]


variable (good : S → Prop) (init : Tape → S) {Q : ℕ}

def states (i : ℕ) : Set (Tape × World) :=
  {x | label good (past step (init x.1) i x.2).run.1}

def accepted (q : ℕ) : Set (Tape × World) :=
  {x | (past step (init x.1) q x.2).run.1 = .inr true}

def Rate (q : ℕ) (ε : ENNReal) : Prop :=
  ∀ (i : Fin q) (t : Tape) (w : World),
    let p := (past step (init t) i.val w).run
    ¬ label good p.1 →
    ((answers step good p.1 p.2 w).card : ENNReal) /
      Fintype.card (↥(fresh step p.1 p.2) → Byte) ≤ ε

abbrev Index (i : ℕ) := Σ t, Histories (past step (init t) i)

def cell (i : ℕ) (h : Index step init i) : Set (Tape × World) :=
  {h.1} ×ˢ fiber (past step (init h.1) i) h.2

theorem partition (i : ℕ) : (⋃ h, cell step init i h) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨t,w⟩
  exact Set.mem_iUnion.mpr ⟨⟨t, ⟨_, w, rfl⟩⟩, rfl, rfl⟩

theorem separate (i : ℕ) : Pairwise (Function.onFun Disjoint (cell step init i)) := by
  rintro ⟨t,a⟩ ⟨u,b⟩ h
  apply Set.disjoint_left.mpr
  rintro ⟨v,w⟩ ⟨(ht : v = t),ha⟩ ⟨(hu : v = u),hb⟩
  subst t u
  exact h (congrArg (Sigma.mk v) (Subtype.ext (ha.symm.trans hb)))

variable [MeasurableSpace Tape] (coins : Measure Tape) [IsProbabilityMeasure coins]

theorem cell_bound {ε : ENNReal} (rate : Rate step good init Q ε)
    (i : Fin Q) (h : Index step init i.val) :
    (coins.prod law) (flip (states step good init) i ∩ cell step init i.val h) ≤
      (coins.prod law) (cell step init i.val h) * ε := by
  obtain ⟨t, ⟨p,w,rfl⟩⟩ := h
  let r := (past step (init t) i.val w).run.1
  let log := (past step (init t) i.val w).run.2
  have he : cell step init i.val ⟨t, ⟨_, w, rfl⟩⟩ =
      {t} ×ˢ assignment (ObservationReplay.footprint log) w := by
    unfold cell fiber
    rw [ObservationReplay.fiber_eq_assignment (OracleProgram.run_replay _)]
  rw [he]
  by_cases hg : label good r
  · have empty : flip (states step good init) i ∩
        ({t} ×ˢ assignment (ObservationReplay.footprint log) w) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨u,v⟩ ⟨⟨_,hn⟩, (hu : u = t), hv⟩
      subst u
      apply hn
      change label good (past step (init t) i.val v).run.1
      rw [ObservationReplay.replay_of_same (OracleProgram.run_replay _) w v hv]
      exact hg
    rw [empty, measure_empty]
    exact bot_le
  apply PrefixBound.bound coins
    (p := ⟨{t}, ObservationReplay.footprint log, fresh step r log, w, rfl,
      Finset.disjoint_sdiff, answers step good r log w, ?_, rate i t w hg⟩)
  rintro ⟨u,v⟩ ⟨⟨hy,_⟩, (hu : u = t), hv⟩
  subst u
  change label good (past step (init t) (i.val+1) v).run.1 at hy
  rw [advance, ObservationReplay.replay_of_same (OracleProgram.run_replay _) w v hv] at hy
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [replay_next step r log w v hv]
  exact hy

variable [Countable Tape] [MeasurableSingletonClass Tape]

theorem flip_bound {ε : ENNReal} (rate : Rate step good init Q ε)
    (i : Fin Q) : (coins.prod law) (flip (states step good init) i) ≤ ε := by
  let _inst : ∀ t, Countable (Histories (past step (init t) i.val)) :=
    fun _ => histories_countable (OracleProgram.run_replay _)
  let μ := coins.prod law
  let e := flip (states step good init) i
  let c := cell step init i.val
  have total : ∑' h, μ (c h) = 1 := by
    rw [← measure_iUnion (separate step init i.val)
      (fun h => (measurableSet_singleton h.1).prod (fiber_measurable
        (OracleProgram.run_replay _) h.2)), partition, measure_univ]
  calc
    μ e = μ (⋃ h, e ∩ c h) := by rw [← Set.inter_iUnion, partition, Set.inter_univ]
    _ ≤ ∑' h, μ (e ∩ c h) := measure_iUnion_le _
    _ ≤ ∑' h, μ (c h) * ε := ENNReal.tsum_le_tsum (cell_bound step good init coins rate i)
    _ = ε := by rw [ENNReal.tsum_mul_right, total, one_mul]

open WhirRomSecurity WhirSoundness

/-- Each observation has room for at most Q previous digest targets.
The count must include any collision-induced transition. -/
def allowance (ε : ℚ) (q : ℕ) : ENNReal :=
  ENNReal.ofReal ((ε + q / ((2 ^ 512 : ℕ) : ℚ) : ℚ) : ℝ)

set_option exponentiation.threshold 512 in
theorem work {ε : ℚ} (hQ : Q ≤ 2 ^ 128)
    (bound : ε ≤ 1 / ((2 ^ 129 : ℕ) : ℚ))
    (initial : ∀ t, ¬ good (init t))
    (noImmediate : ∀ t, step (init t) ≠ .done true)
    (rate : Rate step good init Q (allowance ε Q)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) (accepted step init Q) ≤ Q := by
  have start : ∀ x ∈ accepted step init Q, x ∉ (∅ : Set (Tape × World)) →
      x ∉ states step good init 0 := by
    rintro ⟨t,w⟩ _ _
    change ¬ label good (past step (init t) 0 w).run.1
    unfold past
    rw [OracleMachine.take]
    cases hs : step (init t) with
    | done b =>
      cases b
      · exact Bool.false_ne_true
      · exact (noImmediate t hs).elim
    | _ => exact initial t
  have finish : ∀ x ∈ accepted step init Q, x ∉ (∅ : Set (Tape × World)) →
      x ∈ states step good init Q := by
    intro x hx _
    change label good (past step (init x.1) Q x.2).run.1
    rw [show (past step (init x.1) Q x.2).run.1 = .inr true from hx]
    rfl
  have hc := cover _ _ _ start finish
  rw [Set.empty_union] at hc
  apply work_128_of_ofReal_le
  refine le_trans ?_ (ofReal_rat_le_of_le (bcs_work_security_128 bound hQ))
  calc
    _ ≤ ∑ i : Fin Q, (coins.prod law) (flip (states step good init) i) :=
      (measure_mono hc).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin Q, allowance ε Q :=
      Finset.sum_le_sum fun i _ => flip_bound step good init coins rate i
    _ = ENNReal.ofReal (bcsForgingBound ε Q : ℝ) := by
      have eq : bcsForgingBound ε Q = (Q : ℚ) * (ε + Q / ((2 ^ 512 : ℕ) : ℚ)) := by
        unfold bcsForgingBound
        ring
      rw [eq, Rat.cast_mul, ENNReal.ofReal_mul (by positivity)]
      simp [allowance, Finset.sum_const]

open NativeRootMessage (Digest)

/-- The fresh part of a hash is either the whole digest or empty on a
native log. Read entries belong to the other summand of Coordinate. -/
def hashCoords (x : Input) : Finset Coordinate :=
  Finset.univ.image fun j : Fin 64 => Sum.inr (x, j)

theorem hash_request (s : S) (x : Input) (k : Digest → S)
    (hs : step s = .hash x k) : requested step (.inl s) = hashCoords x := by
  have zero (z : S) (v : World) :
      (OracleProgram.run (OracleMachine.take step 0 z) v).run.2 = [] := by
    rw [OracleMachine.take]
    cases step z <;> rfl
  unfold requested next
  rw [OracleMachine.resume, OracleMachine.take, hs]
  simp only [OracleProgram.run, ObservationReplay.run_bind, zero, List.append_nil]
  change ObservationReplay.footprint [.hash x _] = _
  simp [ObservationReplay.footprint, ObservationReplay.coordinates, hashCoords]

theorem hash_all_or_none (x : Input) (log : List NativeTranscript.Observation) :
    hashCoords x ⊆ ObservationReplay.footprint log ∨
    Disjoint (hashCoords x) (ObservationReplay.footprint log) := by
  classical
  by_cases h : ∃ d, NativeTranscript.Observation.hash x d ∈ log
  · obtain ⟨d,hd⟩ := h
    left
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨.hash x d, List.mem_toFinset.mpr hd, hc⟩
  right
  apply Finset.disjoint_left.mpr
  intro c hc hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp hv
  cases o with
  | start => simp [ObservationReplay.coordinates] at hc
  | output => simp [ObservationReplay.coordinates] at hc
  | hash y d =>
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hc
    have hy : y = x := congrArg Prod.fst (Sum.inr.inj he)
    subst y
    exact h ⟨d,List.mem_toFinset.mp ho⟩

/-- A deterministic or fully cached step incurs zero cost when it preserves
a negative label. This also handles an already terminated rejection. -/
theorem no_fresh (r : S ⊕ Bool) (log : List NativeTranscript.Observation)
    (w : World) (empty : fresh step r log = ∅)
    (stable : ¬ label good (next step r w).run.1) :
    answers step good r log w = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  have eq : patch w (fresh step r log) a = w := by
    funext c
    have hc : c ∉ fresh step r log := by simp [empty]
    simp [patch, hc]
  have b := (Finset.mem_filter.mp ha).2
  rw [eq] at b
  exact stable b

theorem hash_count (s : S) (x : Input) (k : Digest → S)
    (hs : step s = .hash x k) (log : List NativeTranscript.Observation)
    (w : World) (targets : Finset Digest)
    (support : ∀ v, label good (next step (.inl s) v).run.1 → sha512 v x ∈ targets) :
    (answers step good (.inl s) log w).card ≤ targets.card := by
  classical
  let f := fresh step (.inl s) log
  let digest := fun a : ↥f → Byte => sha512 (patch w f a) x
  apply Finset.card_le_card_of_injOn digest
  · intro a ha
    exact support _ (Finset.mem_filter.mp ha).2
  · intro a _ b _ he
    funext c
    obtain ⟨c,hc⟩ := c
    have hm := (Finset.mem_sdiff.mp hc).1
    rw [hash_request step s x k hs] at hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    simpa [digest, sha512, patch, hc] using congrFun he j

theorem hash_card (x : Input) : (hashCoords x).card = 64 := by
  unfold hashCoords
  rw [Finset.card_image_of_injective _ (by intro a b e; exact (Prod.mk.inj (Sum.inr.inj e)).2)]
  simp

def previous (log : List NativeTranscript.Observation) (w : World) : Finset Digest :=
  log.toFinset.image fun o => match o with
    | .hash x _ => sha512 w x
    | _ => fun _ => 0

theorem previous_card (s : S) (i : Fin Q) (w : World) :
    (previous (past step s i.val w).run.2 w).card ≤ Q :=
  Finset.card_image_le.trans ((List.toFinset_card_le _).trans
    ((OracleMachineExposure.log_length_le step i.val s w).trans i.isLt.le))

set_option exponentiation.threshold 512 in
/-- A fresh digest that must hit an earlier hash output can be charged
directly to the collision term, even with an adaptive request sequence. -/
theorem collision_rate (s : S) (x : Input) (k : Digest → S)
    (hs : step s = .hash x k) (log : List NativeTranscript.Observation)
    (w : World) (size : (previous log w).card ≤ Q)
    (unused : Disjoint (hashCoords x) (ObservationReplay.footprint log))
    (hit : ∀ v, label good (next step (.inl s) v).run.1 →
      ∃ y d, NativeTranscript.Observation.hash y d ∈ log ∧ sha512 v x = sha512 w y) :
    ((answers step good (.inl s) log w).card : ENNReal) /
      Fintype.card (↥(fresh step (.inl s) log) → Byte) ≤
        (Q : ENNReal) / ((2 ^ 512 : ℕ) : ENNReal) := by
  have hc := hash_count step good s x k hs log w (previous log w) (by
    intro v hv
    obtain ⟨y,d,hd,he⟩ := hit v hv
    exact Finset.mem_image.mpr ⟨.hash y d,List.mem_toFinset.mpr hd,he.symm⟩)
  have card : (fresh step (.inl s) log).card = 64 := by
    unfold fresh
    rw [hash_request step s x k hs, Finset.sdiff_eq_self_of_disjoint unused, hash_card]
  rw [Fintype.card_fun, Fintype.card_coe, card, show Fintype.card Byte ^ 64 = 2 ^ 512 by
    rw [show Fintype.card Byte = 256 from Fintype.card_fin _]; norm_num]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hc.trans size)) _

/-- For 16 through 24 leading zero bits the first two bytes vanish and
the next byte lies below the indicated cutoff (MSB first). -/
def powPass (cutoff : ℕ) (d : Digest) : Prop :=
  d 0 = 0 ∧ d 1 = 0 ∧ (d 2).val < cutoff

theorem pow_card (cutoff : ℕ) (hits : Finset Digest)
    (valid : ∀ d ∈ hits, powPass cutoff d) :
    hits.card ≤ cutoff * 256 ^ 61 := by
  let tail : ↥hits → Fin cutoff × (Fin 61 → Byte) := fun d =>
    (⟨(d.val 2).val, (valid d.val d.property).2.2⟩,
      fun j => d.val ⟨j.val + 3, by omega⟩)
  have inj : Function.Injective tail := by
    rintro ⟨d,hd⟩ ⟨e,he⟩ h
    obtain ⟨h0,h1,_⟩ := valid d hd
    obtain ⟨g0,g1,_⟩ := valid e he
    apply Subtype.ext
    funext i
    by_cases hi : i.val < 3
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0.trans g0.symm
      · exact h1.trans g1.symm
      · exact Fin.ext (congrArg (@Fin.val cutoff) (congrArg Prod.fst h))
    · have ht := congrFun (congrArg Prod.snd h) ⟨i.val - 3, by omega⟩
      simp only [tail] at ht
      rwa [show (⟨i.val - 3 + 3, by omega⟩ : Fin 64) = i from
        Fin.ext (Nat.sub_add_cancel (by omega))] at ht
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Byte,
    Fintype.card_fin] using Fintype.card_le_of_injective tail inj

/-- The response-dependent continuation may have a different set of bad
query strings for every passing digest. Each fiber must obey the same cap. -/
theorem pow_queries {A : Type} (cutoff : ℕ) (hits : Finset Digest)
    (valid : ∀ d ∈ hits, powPass cutoff d) (bad : Digest → Finset A)
    (n : ℕ) (cap : ∀ d ∈ hits, (bad d).card ≤ n) :
    (hits.sigma bad).card ≤ cutoff * 256 ^ 61 * n := by
  rw [Finset.card_sigma]
  exact (Finset.sum_le_sum cap).trans (by
    simpa using Nat.mul_le_mul_right n (pow_card cutoff hits valid))

set_option exponentiation.threshold 512 in
theorem grinding_factors (hits : Finset Digest) :
    ((∀ d ∈ hits, powPass 64 d) → hits.card * 2 ^ 18 ≤ 2 ^ 512) ∧
    ((∀ d ∈ hits, powPass 128 d) → hits.card * 2 ^ 17 ≤ 2 ^ 512) := by
  constructor
  · intro h
    exact (Nat.mul_le_mul_right _ (pow_card 64 hits h)).trans (by norm_num)
  · intro h
    exact (Nat.mul_le_mul_right _ (pow_card 128 hits h)).trans (by norm_num)

/-- A fully cached transition needs only deterministic preservation.
For a fresh SHA-512 lookup the collision case is counted from the log.
Other cases require a protocol-specific finite count. -/
inductive Reason (ε : ℚ) (q : ℕ) (r : S ⊕ Bool)
    (log : List NativeTranscript.Observation) (w : World) : Prop
  | cached (empty : fresh step r log = ∅)
      (stable : ¬ label good (next step r w).run.1)
  | collision (s : S) (hr : r = .inl s) (x : Input) (k : Digest → S)
      (hs : step s = .hash x k)
      (unused : Disjoint (hashCoords x) (ObservationReplay.footprint log))
      (hit : ∀ v, label good (next step (.inl s) v).run.1 →
        ∃ y d, NativeTranscript.Observation.hash y d ∈ log ∧ sha512 v x = sha512 w y)
  | counted (bound : ((answers step good r log w).card : ENNReal) /
      Fintype.card (↥(fresh step r log) → Byte) ≤ ENNReal.ofReal (ε : ℝ))

def Checks (q : ℕ) (ε : ℚ) : Prop :=
  ∀ (i : Fin q) (t : Tape) (w : World),
    let p := (past step (init t) i.val w).run
    ¬ label good p.1 → Reason step good ε q p.1 p.2 w

set_option exponentiation.threshold 512 in
omit [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] in
theorem checked_rate {ε cap : ℚ} (nonneg : 0 ≤ cap) (le : ε ≤ cap)
    (checks : Checks step good init Q ε) :
    Rate step good init Q (allowance cap Q) := by
  intro i t w
  dsimp only
  intro neg
  cases checks i t w neg with
  | cached empty stable =>
    rw [no_fresh step good _ _ _ empty stable, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact bot_le
  | collision s hr x k hs unused hit =>
    rw [hr]
    apply (collision_rate step good s x k hs _ w (previous_card step (init t) i w) unused hit).trans
    have hl : (Q : ℚ) / ((2 ^ 512 : ℕ) : ℚ) ≤ cap + Q / ((2 ^ 512 : ℕ) : ℚ) :=
      le_add_of_nonneg_left nonneg
    have h := ofReal_rat_le_of_le hl
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast] at h
    exact h
  | counted h =>
    exact h.trans (ofReal_rat_le_of_le (le.trans (le_add_of_nonneg_right (by positivity))))

theorem protocol13_work (hQ : Q ≤ 2 ^ 128)
    (initial : ∀ t, ¬ good (init t))
    (noImmediate : ∀ t, step (init t) ≠ .done true)
    (checks : Checks step good init Q (round7Protocol13ClassicalTotalRbrError goldExt4Size)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) (accepted step init Q) ≤ Q :=
  work step good init coins hQ le_rfl initial noImmediate
    (checked_rate step good init (by positivity) round7Protocol13_classical_total_rbr_129 checks)

theorem protocol14_work (hQ : Q ≤ 2 ^ 128)
    (initial : ∀ t, ¬ good (init t))
    (noImmediate : ∀ t, step (init t) ≠ .done true)
    (checks : Checks step good init Q (round7Protocol14HvzkClassicalTotalRbrError goldExt4Size)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) (accepted step init Q) ≤ Q :=
  work step good init coins hQ le_rfl initial noImmediate
    (checked_rate step good init (by positivity) round7Protocol14_hvzk_classical_total_rbr_129 checks)

/-- One WHIR grinding check on the serialized domain tag, seed and nonce.
The caller supplies the bytes. This is a single fresh trial, with no claim
that a reused input furnishes an independent second trial. -/
def grind (x : Input) (cutoff : ℕ) : Option Bool → OracleMachine.Command (Option Bool) Bool
  | none => .hash x fun d => some (decide (d 0 = 0 ∧ d 1 = 0 ∧ (d 2).val < cutoff))
  | some b => .done b

theorem grind_result (x : Input) (cutoff : ℕ) (w : World) :
    (past (grind x cutoff) none 1 w).run.1 = .inr true ↔
      powPass cutoff (sha512 w x) := by
  change Sum.inr (α := Option Bool) (decide ((sha512 w x) 0 = 0 ∧
    (sha512 w x) 1 = 0 ∧ ((sha512 w x) 2).val < cutoff)) = Sum.inr true ↔ _
  rw [Sum.inr.injEq, decide_eq_true_eq]
  rfl

set_option exponentiation.threshold 512 in
theorem grind_bound (x : Input) (cutoff : ℕ) :
    (coins.prod law) (accepted (grind x cutoff) (fun _ : Tape => none) 1) ≤
      ((cutoff * 256 ^ 61 : ℕ) : ENNReal) / ((2 ^ 512 : ℕ) : ENNReal) := by
  let g := grind x cutoff
  let no := fun _ : Option Bool => False
  let start := fun _ : Tape => (none : Option Bool)
  have same : accepted g start 1 = flip (states g no start) (0 : Fin 1) := by
    ext y
    constructor
    · intro h
      refine ⟨?_,fun hn => hn⟩
      change label no (past g none 1 y.2).run.1
      rw [show (past g none 1 y.2).run.1 = .inr true from h]
      rfl
    · intro h
      exact congrArg Sum.inr h.1
  rw [same]
  apply flip_bound g no start coins
  intro i t w
  have hi : i.val = 0 := by omega
  rw [hi]
  dsimp only
  intro _
  let r : Option Bool ⊕ Bool := .inl none
  let f := fresh g r []
  let hits := (Set.toFinite {d : Digest | powPass cutoff d}).toFinset
  have mem (d : Digest) : d ∈ hits ↔ powPass cutoff d :=
    Set.Finite.mem_toFinset (Set.toFinite {z : Digest | powPass cutoff z})
  have valid : ∀ d ∈ hits, powPass cutoff d :=
    fun d hd => (mem d).mp hd
  have count : (answers g no r [] w).card ≤ hits.card := by
    apply hash_count g no none x
      (fun d => some (decide (d 0 = 0 ∧ d 1 = 0 ∧ (d 2).val < cutoff))) rfl
    intro v hy
    apply (mem _).mpr
    apply (grind_result x cutoff v).mp
    exact congrArg Sum.inr hy
  have card : f.card = 64 := by
    have req : requested g r = hashCoords x :=
      hash_request g none x (fun d => some (decide (d 0 = 0 ∧ d 1 = 0 ∧ (d 2).val < cutoff))) rfl
    simp [f, fresh, req, ObservationReplay.footprint, hash_card]
  change ((answers g no r [] w).card : ENNReal) / Fintype.card (↥f → Byte) ≤ _
  rw [Fintype.card_fun, Fintype.card_coe, card, show Fintype.card Byte ^ 64 = 2 ^ 512 by
    rw [show Fintype.card Byte = 256 from Fintype.card_fin _]; norm_num]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (count.trans (pow_card cutoff hits valid))) _

end
end FormalProof4FHE.HasteBoots.WhirMachinePrefixes
