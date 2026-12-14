module
public import FormalProof4FHE.HasteBoots.WhirSharedMachine
public import FormalProof4FHE.HasteBoots.WhirTaylor

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCandidateLedger

open WhirCounting WhirGoldFour WhirSharedMachine WhirClassicalRounds WhirParameters
open WhirJointQueries InputIndexedOracle
open NativeRootMessage (Digest)
open Polynomial MeasureTheory WhirSoundness LiftWhirAndGkr WhirPbsSoundness WhirRomSecurity
open scoped Classical
noncomputable section

abbrev Candidate := K[X]

/-- All polynomials satisfying the predicate are included. There is
no separately supplied list and no list completeness hypothesis. -/
structure Candidates where
  accepts : Candidate → Prop
  bounded : ∀ t : Finset Candidate, (∀ p ∈ t, accepts p) → t.card ≤ 2^36

def fromCertificate {a β k : ℕ} {agr : ℚ}
    (cert : Certificate (2^(a+β)) k agr) (limit : cert.B ≤ 21) (bits : a+β ≤ 20)
    (xs ys : Fin (2^(a+β)) → K) (distinct : Function.Injective xs) : Candidates where
  accepts := Close k cert.A xs ys
  bounded := by
    intro t h
    have small : WhirTaylor.small cert := by
      have n : 2^(a+β) ≤ (2:ℕ)^20 := Nat.pow_le_pow_right (by decide) bits
      have cap := (numeric cert).1.1.trans (numeric cert).1.2.1
      unfold WhirTaylor.small NativeFields.goldilocksModulus
      omega
    refine (WhirTaylor.gold_list cert limit small xs ys distinct t h).trans ?_
    unfold bjListSize
    exact Nat.pow_le_pow_right (by decide) (by omega)

def auxiliary (xs ys : Fin (2^14) → K) (distinct : Function.Injective xs) : Candidates where
  accepts := Close 128 1489 xs ys
  bounded := fun t h => (aux_last_list xs ys distinct t h).trans (by decide)

theorem domains :
    (∀ i : Fin round7Role0C128Schedule.numRounds, round7Role0C128Schedule.roundDomainBits i ≤ 20) ∧
    (∀ i : Fin step6Role2V13C128Schedule.numRounds, step6Role2V13C128Schedule.roundDomainBits i ≤ 20) ∧
    (∀ i : Fin step6Role2V14C128Schedule.numRounds, step6Role2V14C128Schedule.roundDomainBits i ≤ 20) ∧
    (∀ i : Fin round7Aux4M15C128Schedule.numRounds, round7Aux4M15C128Schedule.roundDomainBits i ≤ 20) := by
  decide +kernel

abbrev Slot := Fin (2^36)

theorem Candidates.enumerable (c : Candidates) :
    ∃ f : Slot → Candidate, ∀ p, c.accepts p → ∃ j, f j = p := by
  have finite : {p | c.accepts p}.Finite := by
    by_contra inf
    obtain ⟨t,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf (2^36+1)
    have h := c.bounded t (fun _ hp => sub hp)
    omega
  let t := finite.toFinset
  have bound := c.bounded t (fun p hp => finite.mem_toFinset.mp hp)
  let f : Slot → Candidate := fun i =>
    if h : i.val < t.card then (t.equivFin.symm ⟨i.val,h⟩).val else 0
  refine ⟨f,fun p hp => ?_⟩
  let j := t.equivFin ⟨p,finite.mem_toFinset.mpr hp⟩
  refine ⟨Fin.castLE bound j,?_⟩
  simp only [f,Fin.val_castLE,j.isLt,↓reduceDIte,Fin.eta]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply _)

def Candidates.slot (c : Candidates) := c.enumerable.choose

theorem Candidates.covers (c : Candidates) (p : Candidate) (h : c.accepts p) :
    ∃ i, c.slot i = p := c.enumerable.choose_spec p h

/-- The list of every close polynomial fits into the ledger's slots.
The plain and masked rounds use the same slot type. -/
def Listed (sched : WhirSchedule) (tail : ℕ) (i : Fin sched.numRounds) :=
  let n := 2^sched.roundDomainBits i
  let k := 2^sched.roundVars i + if i.val = 0 then tail else 0
  ∀ xs ys : Fin n → K, Function.Injective xs →
    ∃ c : Candidates, (∀ p, c.accepts p ↔
      p.natDegree < k ∧ round7AgreementUpper (sched.roundLogInvRate i) ≤
        ((WhirAgreement.matchesAt xs ys p).card : ℚ) / n) ∧
      ∀ p, c.accepts p → ∃ j, c.slot j = p

theorem listed (sched : WhirSchedule) (tail : ℕ) (i : Fin sched.numRounds)
    (c : Round sched tail i) (limit : c.B ≤ 21) (bits : sched.roundDomainBits i ≤ 20) :
    Listed sched tail i := by
  unfold Listed
  intro n k xs ys distinct
  let base := fromCertificate (a := sched.roundDomainBits i) (β := 0)
    c limit bits xs ys distinct
  let ok := fun p : Candidate => p.natDegree < k ∧
    round7AgreementUpper (sched.roundLogInvRate i) ≤
      ((WhirAgreement.matchesAt xs ys p).card : ℚ) / n
  have sub (p) (h : ok p) : base.accepts p := by
    refine ⟨h.1,WhirAgreement.matchesAt xs ys p,?_,fun _ hj => (Finset.mem_filter.mp hj).2⟩
    have hn : (0:ℚ) < n := by unfold n; positivity
    have ratio := c.fraction.trans h.2
    have bound := (div_le_div_iff_of_pos_right hn).mp ratio
    exact_mod_cast bound
  let result : Candidates := ⟨ok,fun t h => base.bounded t (fun p hp => sub p (h p hp))⟩
  exact ⟨result,fun _ => Iff.rfl,result.covers⟩

theorem all_listed :
    (∀ i, Listed round7Role0C128Schedule 0 i) ∧
    (∀ i, Listed round7Role0C128Schedule 228 i) ∧
    (∀ i, Listed step6Role2V13C128Schedule 0 i) ∧
    (∀ i, Listed step6Role2V14C128Schedule 0 i) ∧
    (∀ i, Listed round7Aux4M15C128Schedule 0 i) := by
  obtain ⟨l,m,p,q,r⟩ := WhirCounting.limits
  obtain ⟨a,b,c,d⟩ := domains
  exact ⟨fun i => listed _ _ i (main13 i) (l i) (a i),
    fun i => listed _ _ i (main14 i) (m i) (a i),
    fun i => listed _ _ i (key13 i) (p i) (b i),
    fun i => listed _ _ i (key14 i) (q i) (c i),
    fun i => listed _ _ i (aux14 i) (r i) (d i)⟩

/-- Both lists, the pair comparison and the chosen transcript can vary
with the checkpoint. The lists depend on the complete pre-challenge bytes. -/
structure Checkpoint (S A : Type) where
  profile : Digest
  left : Input → Candidates
  right : Input → Candidates
  compare : Input → Candidate → Candidate → Attempt
  output : Log (S ⊕ A) → Input

variable {S A : Type} (step : S → OracleMachine.Command S A) (s : S) (q : ℕ)

def loss (c : Checkpoint S A) : Set World := {u |
  let pre := c.output (history step q s u)
  ∃ p r, (c.left pre).accepts p ∧ (c.right pre).accepts r ∧
    target c.profile (fun x => c.compare x p r) (2^19) pre (shared u)}

def trial (c : Checkpoint S A) (i : Slot × Slot) (x : Input) :=
  c.compare x ((c.left x).slot i.1) ((c.right x).slot i.2)

theorem indexed {ι : Type} [Fintype ι] (event : Set World) (events : ι → Set World)
    (bound : ENNReal) (cover : event ⊆ ⋃ i, events i)
    (rate : ∀ i, law (events i) ≤ bound) :
    law event ≤ (Fintype.card ι : ENNReal) * bound := by
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le law events).trans ?_)
  simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rate i)

theorem slots_card (n : ℕ) : Fintype.card (Fin (2^n) × Fin (2^n)) = 2^(n+n) := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_add]

theorem pair_bound (c : Checkpoint S A) :
    law (loss step s q c) ≤ (2^72 : ENNReal) * ((↑(q+1 : ℕ) : ENNReal) * (1 / 2^236)) := by
  let events := fun i : Slot × Slot => {u |
    target c.profile (trial c i) (2^19) (c.output (history step q s u)) (shared u)}
  have sub : loss step s q c ⊆ ⋃ i, events i := by
    rintro u ⟨p,r,hp,hr,hit⟩
    obtain ⟨i,ei⟩ := Candidates.covers _ _ hp
    obtain ⟨j,ej⟩ := Candidates.covers _ _ hr
    refine Set.mem_iUnion.mpr ⟨(i,j),?_⟩
    simp only [events, Set.mem_ofPred_eq, target,trial,ei,ej]
    exact hit
  have bound (i : Slot × Slot) : law (events i) ≤ ((q+1 : ℕ) : ENNReal) * (1 / 2^236) :=
    (typed_search step s q _ c.profile (trial c i) c.output).trans
      (mul_le_mul_of_nonneg_left (WhirGoldFour.numeric _ le_rfl) bot_le)
  have h := indexed _ events _ sub bound
  exact h.trans (mul_le_mul_of_nonneg_right (by
    rw [show Fintype.card (Slot × Slot) = 2^72 from slots_card 36]
    exact le_of_eq (by norm_num)) bot_le)

def checks13 := round7Role0C128Schedule.foldingFactors.sum +
  step6Role2V13C128Schedule.foldingFactors.sum
def checks14 := round7Role0C128Schedule.foldingFactors.sum +
  step6Role2V14C128Schedule.foldingFactors.sum + round7Aux4M15C128Schedule.foldingFactors.sum

theorem checkpoints : checks13 = 17 ∧ checks14 = 27 := by decide +kernel

def losses {n : ℕ} (checks : Fin n → Checkpoint S A) : Set World :=
  ⋃ i, loss step s q (checks i)

def extra : ℚ := 32 * (2^72 * (2 * (1 / 2^236)))

theorem extra_eq : extra = 1 / 2^158 := by norm_num [extra]

theorem losses_bound {n : ℕ} (checks : Fin n → Checkpoint S A) (slots : n ≤ 32)
    (positive : 0 < q) :
    law (losses step s q checks) ≤ ENNReal.ofReal (((q : ℚ) * extra : ℚ) : ℝ) := by
  have h := indexed (losses step s q checks) (fun i => loss step s q (checks i)) _
    (Set.Subset.refl _) (fun i => pair_bound step s q (checks i))
  rw [Fintype.card_fin] at h
  have m : (n : ENNReal) ≤ 32 := by exact_mod_cast slots
  have b : ((q+1 : ℕ) : ENNReal) ≤ 2 * q := by exact_mod_cast (show q+1 ≤ 2*q by omega)
  refine h.trans ?_
  calc
    _ ≤ 32 * (2^72 * ((2 * (q : ENNReal)) * (1 / 2^236))) := by gcongr
    _ = _ := by
      unfold extra
      push_cast
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      ring

set_option exponentiation.threshold 512
theorem p13 :
    round7Protocol13ClassicalTotalRbrError goldExt4Size + extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold round7Protocol13ClassicalTotalRbrError
  have small :
      pbsAlgebraicPiopError goldExt4Size + epsMultGkrBatched 21 18 goldExt4Size +
        epsMultGkrBatched 13 9 goldExt4Size + extra ≤ 1 / (2^132 : ℚ) := by
    unfold pbsAlgebraicPiopError epsMultGkrBatched epsLogUpGkrSingle goldExt4Size goldilocksPrime extra
    norm_num
  linarith only [small,round7Role0_c128_rbr_130,round7Role2V13_c128_rbr_131]

theorem p14 :
    round7Protocol14HvzkClassicalTotalRbrError goldExt4Size + extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold round7Protocol14HvzkClassicalTotalRbrError
  have small :
      pbsAlgebraicPiopError goldExt4Size + epsLogUpGkrBatched 21 18 goldExt4Size +
        epsLogUpGkrBatched 13 9 goldExt4Size + epsHiddenFinalAccHandoffPacked 4 8 goldilocksPrime +
        epsAuxBatchAlgebraicR7 2048 15 goldExt4Size + extra ≤ 1 / (2^132 : ℚ) := by
    unfold pbsAlgebraicPiopError epsLogUpGkrBatched epsLogUpGkrSingle epsHiddenFinalAccHandoffPacked
      epsAuxBatchAlgebraicR7 goldExt4Size goldilocksPrime extra
    norm_num
  linarith only [small,round7Role0_veilZk_c128_rbr_130,round7Role2V14_c128_rbr_131,
    round7Aux4M15_c128_rbr_131]

open WhirRoundState
open WhirMachinePrefixes (allowance)

def cap : ℚ := 1 / ((2^129 : ℕ) : ℚ) - extra

theorem cap_nonneg : 0 ≤ cap := by
  rw [cap,extra_eq]
  norm_num

theorem budget (hq : q ≤ 2^128) :
    ENNReal.ofReal (((q : ℚ) * extra : ℚ) : ℝ) + ∑ _ : Fin q, allowance cap q ≤
      ENNReal.ofReal (((q : ℚ) / ((2^128 : ℕ) : ℚ) : ℚ) : ℝ) := by
  have sum : (∑ _ : Fin q, allowance cap q) = ENNReal.ofReal (bcsForgingBound cap q : ℝ) := by
    have eq : bcsForgingBound cap q = (q : ℚ) * (cap + q / ((2 ^ 512 : ℕ) : ℚ)) := by
      unfold bcsForgingBound
      ring
    rw [eq, Rat.cast_mul, ENNReal.ofReal_mul (by positivity)]
    simp [allowance, Finset.sum_const]
  have pos : 0 ≤ bcsForgingBound cap q := by
    have := cap_nonneg
    unfold bcsForgingBound
    positivity
  have nonneg : 0 ≤ extra := by rw [extra_eq]; positivity
  rw [sum, ← ENNReal.ofReal_add (by positivity) (by positivity), ← Rat.cast_add]
  apply ofReal_rat_le_of_le
  have join : q * extra + bcsForgingBound cap q = bcsForgingBound (cap + extra) q := by
    unfold bcsForgingBound
    ring
  rw [join]
  exact bcs_work_security_128 (by rw [cap,sub_add_cancel]) hq

section Machine
variable (machine : S → OracleMachine.Command S Bool) (init : S) (good : S → Prop)

def marked (i : ℕ) : Set World :=
  {u | WhirMachinePrefixes.label good (history machine i init u).1}

def accepts (fuel : ℕ) : Set World :=
  {u | (history machine fuel init u).1 = .inr true}

/-- Only flips outside the explicitly counted joint sumcheck and folding
event require a remaining bound. The history uses one shared SHAKE oracle. -/
def Remaining {n : ℕ} (checks : Fin n → Checkpoint S Bool) (fuel : ℕ) (eps : ℚ) :=
  ∀ i : Fin fuel, law (flip (marked machine init good) i \ losses machine init fuel checks) ≤
    allowance eps fuel

theorem work {n : ℕ} (checks : Fin n → Checkpoint S Bool) (slots : n ≤ 32)
    {fuel : ℕ} (hq : fuel ≤ 2^128) {eps : ℚ} (ledger : eps + extra ≤ 1 / ((2^129 : ℕ) : ℚ))
    (initial : ¬good init) (noImmediate : machine init ≠ .done true)
    (remaining : Remaining machine init good checks fuel eps) :
    (2 : ENNReal)^128 * law (accepts machine init fuel) ≤ fuel := by
  have start (u : World) : u ∉ marked machine init good 0 := by
    change ¬WhirMachinePrefixes.label good (history machine 0 init u).1
    unfold history
    rw [OracleMachine.take]
    cases h : machine init with
    | done b =>
      cases b
      · exact Bool.false_ne_true
      · exact (noImmediate h).elim
    | _ => exact initial
  have finish (u : World) (hu : u ∈ accepts machine init fuel) :
      u ∈ marked machine init good fuel := by
    change WhirMachinePrefixes.label good (history machine fuel init u).1
    rw [show (history machine fuel init u).1 = .inr true from hu]
    rfl
  by_cases z : fuel = 0
  · subst fuel
    have empty : accepts machine init 0 = ∅ :=
      Set.eq_empty_of_forall_notMem (fun u h => start u (finish u h))
    simp [empty]
  let bad := losses machine init fuel checks
  let others := fun i : Fin fuel => flip (marked machine init good) i \ bad
  have coverage : accepts machine init fuel ⊆ bad ∪ ⋃ i, others i := by
    intro u hu
    by_cases h : u ∈ bad
    · exact Or.inl h
    have cov := cover (Q := fuel) (marked machine init good) (accepts machine init fuel) bad
      (fun v _ _ => start v) (fun v hv _ => finish v hv) hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cov.resolve_left h)
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi,h⟩)
  apply work_128_of_ofReal_le
  refine (measure_mono coverage).trans ((measure_union_le _ _).trans (le_trans ?_ (budget fuel hq)))
  refine add_le_add (losses_bound machine init fuel checks slots (Nat.pos_of_ne_zero z))
    ((measure_iUnion_fintype_le law others).trans (Finset.sum_le_sum ?_))
  intro i _
  refine (remaining i).trans (ofReal_rat_le_of_le (add_le_add_left ?_ _))
  exact le_sub_iff_add_le.mpr ledger

theorem protocol13 (checks : Fin checks13 → Checkpoint S Bool)
    {fuel : ℕ} (hq : fuel ≤ 2^128) (initial : ¬good init) (noImmediate : machine init ≠ .done true)
    (remaining : Remaining machine init good checks fuel
      (round7Protocol13ClassicalTotalRbrError goldExt4Size)) :
    (2 : ENNReal)^128 * law (accepts machine init fuel) ≤ fuel :=
  work machine init good checks (by rw [checkpoints.1]; decide) hq p13 initial noImmediate remaining

theorem protocol14 (checks : Fin checks14 → Checkpoint S Bool)
    {fuel : ℕ} (hq : fuel ≤ 2^128) (initial : ¬good init) (noImmediate : machine init ≠ .done true)
    (remaining : Remaining machine init good checks fuel
      (round7Protocol14HvzkClassicalTotalRbrError goldExt4Size)) :
    (2 : ENNReal)^128 * law (accepts machine init fuel) ≤ fuel :=
  work machine init good checks (by rw [checkpoints.2]; decide) hq p14 initial noImmediate remaining

open ObservationReplay OracleHistoryCharge

/-- The fresh answer space is determined by the shared stream history.
A digest read can overlap an arbitrary earlier byte range. -/
def prior (i : ℕ) (u : World) : Finset Coordinate :=
  footprint ((history machine i init u).2.map view)

def unseen (i : ℕ) (u : World) : Finset Coordinate :=
  prior machine init (i+1) u \ prior machine init i u

/-- A deterministic obligation for each reachable negative prefix.
Assignments that can only lead to an already counted loss are omitted. -/
def Local {n : ℕ} (checks : Fin n → Checkpoint S Bool) (fuel : ℕ) (eps : ℚ) :=
  ∀ i : Fin fuel, ∀ u : World, u ∉ marked machine init good i.val →
    ∃ bad : Finset (↥(unseen machine init i.val u) → Byte),
      (bad.card : ENNReal) / Fintype.card (↥(unseen machine init i.val u) → Byte) ≤ allowance eps fuel ∧
      ∀ v ∈ assignment (prior machine init i.val u) u,
        v ∈ marked machine init good (i.val+1) → v ∉ losses machine init fuel checks →
          (fun j => v j.val) ∈ bad

theorem mass (old new : Finset Coordinate) (u : World) (disjoint : Disjoint new old)
    (a : ↥new → Byte) :
    law {x ∈ assignment old u | (fun c : ↥new => x c.val) = a} ≤
      law (assignment old u) / Fintype.card (↥new → Byte) := by
  let w : World := fun c => if h : c ∈ new then a ⟨c,h⟩ else u c
  refine (measure_mono (show _ ⊆ assignment (old ∪ new) w from ?_)).trans ?_
  · rintro v ⟨same,ans⟩ c hc
    by_cases h : c ∈ new
    · simpa [w,h] using congrFun ans ⟨c,h⟩
    · simpa [w,h] using same c ((Finset.mem_union.mp hc).resolve_right h)
  · rw [assignment_mass, assignment_mass, Finset.card_union_of_disjoint disjoint.symm,
      pow_add, Fintype.card_fun, Fintype.card_coe]
    simp [Byte,div_eq_mul_inv,ENNReal.inv_pow]

theorem local_remaining {n : ℕ} (checks : Fin n → Checkpoint S Bool) {fuel : ℕ} {eps : ℚ}
    (conditions : Local machine init good checks fuel eps) :
    Remaining machine init good checks fuel eps := by
  intro i
  let past := saved machine init i.val
  have rep : Replayable past := saved_replay machine init _
  let _inst := histories_countable rep
  let e := flip (marked machine init good) i \ losses machine init fuel checks
  have rate (h : Histories past) : law (e ∩ OracleHistoryCharge.fiber past h) ≤ law (OracleHistoryCharge.fiber past h) * allowance eps fuel := by
    obtain ⟨_,u,rfl⟩ := h
    unfold OracleHistoryCharge.fiber
    rw [fiber_eq_assignment rep u]
    have eq : footprint (past u).run.2 = prior machine init i.val u := by
      dsimp only [past]
      rw [saved_run]
      rfl
    rw [eq]
    by_cases pos : u ∈ marked machine init good i.val
    · have empty : e ∩ assignment (prior machine init i.val u) u = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨⟨⟨_,neg⟩,_⟩,same⟩
        rw [← eq] at same
        have trace := replay_of_same rep u v same
        dsimp only [past] at trace
        rw [saved_run,saved_run] at trace
        have state := congrArg recover (Sum.inl.inj (congrArg Prod.fst trace))
        simp only [recover_pack] at state
        apply neg
        change WhirMachinePrefixes.label good (history machine i.val init v).1
        rw [state]
        exact pos
      rw [empty,measure_empty]
      exact bot_le
    obtain ⟨bad,cap,coverBad⟩ := conditions i u pos
    apply count_bad_answers law e _ (fun v j => v j.val) bad _ _ _ cap
    · rintro v ⟨⟨⟨hy,_⟩,outside⟩,same⟩
      exact coverBad v same hy outside
    · exact fun a _ => mass _ _ u Finset.disjoint_sdiff.symm a
  calc
    law e = law (⋃ h, e ∩ OracleHistoryCharge.fiber past h) := by rw [← Set.inter_iUnion, fibers_cover, Set.inter_univ]
    _ ≤ ∑' h, law (e ∩ OracleHistoryCharge.fiber past h) := measure_iUnion_le _
    _ ≤ ∑' h, law (OracleHistoryCharge.fiber past h) * allowance eps fuel := ENNReal.tsum_le_tsum rate
    _ = _ := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint past)
                    (OracleHistoryCharge.fiber_measurable rep), fibers_cover, measure_univ, one_mul]

theorem checked_work {n : ℕ} (checks : Fin n → Checkpoint S Bool) (slots : n ≤ 32)
    {fuel : ℕ} (hq : fuel ≤ 2^128) {eps : ℚ} (ledger : eps + extra ≤ 1 / ((2^129 : ℕ) : ℚ))
    (initial : ¬good init) (noImmediate : machine init ≠ .done true)
    (conditions : Local machine init good checks fuel eps) :
    (2 : ENNReal)^128 * law (accepts machine init fuel) ≤ fuel :=
  work machine init good checks slots hq ledger initial noImmediate
    (local_remaining machine init good checks conditions)
end Machine

end
end FormalProof4FHE.HasteBoots.WhirCandidateLedger
