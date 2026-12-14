module
public import FormalProof4FHE.HasteBoots.WhirMachinePrefixes
public import FormalProof4FHE.HasteBoots.NativeAtomicIndexLaw

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirJointQueries
open MeasureTheory ProbabilityTheory InputIndexedOracle WhirMachinePrefixes
open NativeRootMessage (Digest)
open NativeIndexRequest (typedDraws)
open NativeAtomicIndexLaw (splitBlock splitBlock_snd)

noncomputable section
abbrev Slots (t : ℕ) := Fin 64 ⊕ Fin (t * 8)
abbrev Raw (t : ℕ) := Slots t → Byte

def coord (hashInput query : Input) (t : ℕ) : Slots t → Coordinate
  | .inl j => .inr (hashInput, j)
  | .inr j => .inl (query, j.val)

theorem distinct (x y : Input) (t : ℕ) : Function.Injective (coord x y t) := by
  rintro (a|a) (b|b) h <;> simp [coord] at h ⊢ <;> first | exact h | exact Fin.ext h

variable {t bits : ℕ}
def digest (a : Raw t) : Digest := fun j => a (.inl j)
def raw (a : Raw t) : Fin (t*8) → Byte := fun j => a (.inr j)

def success (cut : ℕ) (allowed : Finset (Fin (2^bits))) (a : Raw t) : Prop :=
  powPass cut (digest a) ∧ ∀ j, typedDraws bits t (raw a) j ∈ allowed

theorem count (fits : bits ≤ 64) (cut : ℕ) (allowed : Finset (Fin (2^bits)))
    (hits : Finset (Raw t)) (ok : ∀ a ∈ hits, success cut allowed a) :
    hits.card ≤ cut * 256 ^ 61 * ((2^(64-bits))^t * allowed.card^t) := by
  classical
  let ds := hits.image digest
  have valid : ∀ d ∈ ds, powPass cut d := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (ok a ha).1
  let pack : ↥hits → ↥ds × (Fin t → Fin (2^(64-bits))) × (Fin t → ↥allowed) :=
    fun a => (⟨digest a.val, Finset.mem_image_of_mem _ a.property⟩,
      (splitBlock bits t fits (raw a.val)).1,
      fun j => ⟨typedDraws bits t (raw a.val) j, (ok a.val a.property).2 j⟩)
  have inj : Function.Injective pack := by
    intro a b he
    have hd : digest a.val = digest b.val := congrArg Subtype.val (congrArg Prod.fst he)
    have hr : raw a.val = raw b.val := by
      apply (splitBlock bits t fits).injective
      apply Prod.ext
      · have h := congrArg (fun z => z.2.1) he
        exact h
      rw [splitBlock_snd, splitBlock_snd]
      funext j
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd (congrArg Prod.snd he)) j)
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact congrFun hd j
    | inr j => exact congrFun hr j
  have h := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (pow_card cut ds valid))

def observe (x y : Input) (t : ℕ) (w : World) : Raw t := fun i => w (coord x y t i)

theorem measurable_observe (x y : Input) (t : ℕ) : Measurable (observe x y t) :=
  Measurable.of_eval fun i => measurable_pi_apply (coord x y t i)

theorem uniform (x y : Input) (event : Set (Raw t)) :
    law (observe x y t ⁻¹' event) =
      ((event.toFinite.toFinset.card : ℕ) : ENNReal) / (256 ^ (64 + t * 8) : ℕ) := by
  have hm := (Set.to_countable event).measurableSet
  rw [← Measure.map_apply (measurable_observe x y t) hm]
  unfold observe
  rw [finite_coordinates_uniform _ (distinct x y t), uniformOn,
    cond_apply MeasurableSet.univ, Set.univ_inter, Measure.count_apply_finite _ event.toFinite,
    Measure.count_apply_finite _ (Set.toFinite _)]
  rw [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_sum]
  simp only [Byte, Fintype.card_fin, div_eq_mul_inv, mul_comm]

/-- Budget before rounding the agreement fraction upwards. -/
def budget (cut t bits allowed : ℕ) : ℚ :=
  (cut / (256 : ℚ)^3) * ((allowed : ℚ) / 2^bits)^t

theorem ratio (fits : bits ≤ 64) (cut t n : ℕ) :
    ((cut * 256 ^ 61 * ((2^(64-bits))^t * n^t) : ℕ) : ℚ) /
      ((256 ^ (64 + t * 8) : ℕ) : ℚ) = budget cut t bits n := by
  push_cast
  unfold budget
  have he : (256 : ℚ) ^ (64 + t * 8) =
      256^61 * 256^3 * ((2^(64-bits))^t * (2^bits)^t) := by
    rw [← mul_pow, ← pow_add (2 : ℚ) (64-bits) bits, Nat.sub_add_cancel fits,
      show (2 : ℚ)^64 = 256^8 by norm_num, ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm 8 t]
  rw [he, div_pow]
  field_simp
  ring

theorem joint (x y : Input) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Finset (Fin (2^bits))) :
    law {w | success cut allowed (observe x y t w)} ≤
      ENNReal.ofReal (budget cut t bits allowed.card : ℝ) := by
  let event := {a : Raw t | success cut allowed a}
  have hc := count fits cut allowed event.toFinite.toFinset
    (fun _ ha => (Set.Finite.mem_toFinset event.toFinite).mp ha)
  change law (observe x y t ⁻¹' event) ≤ _
  rw [uniform, ← ratio fits, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _

/-- Conditional on the exact past, use the actual posterior on overlapping
reads. This equality has no freshness or disjointness hypothesis. -/
theorem posterior (ρ : Coordinate → Coordinate) (x y : Input) (t cut : ℕ) (allowed : Finset (Fin (2^bits)))
    (seen : Finset Coordinate) (w : World) :
    law (assignment seen w ∩ {v | success cut allowed (observe x y t (fun c => v (ρ c)))}) =
    law (assignment seen w) *
      law {v | success cut allowed (observe x y t (fun c => OraclePosterior.override seen w v (ρ c)))} := by
  apply OraclePosterior.assignment_event
  exact ((Set.to_countable {a : Raw t | success cut allowed a}).measurableSet).preimage
    ((measurable_observe x y t).comp (Measurable.of_eval fun i => measurable_pi_apply (ρ i)))

theorem fresh_joint (ρ : Coordinate → Coordinate) (inj : Function.Injective ρ) (x y : Input) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Finset (Fin (2^bits))) (seen : Finset Coordinate) (w : World)
    (unused : ∀ i, ρ (coord x y t i) ∉ seen) :
    law (assignment seen w ∩ {v | success cut allowed (observe x y t (fun c => v (ρ c)))}) ≤
    law (assignment seen w) * ENNReal.ofReal (budget cut t bits allowed.card : ℝ) := by
  have eq (v : World) : observe x y t (fun c => OraclePosterior.override seen w v (ρ c)) =
      observe x y t (fun c => v (ρ c)) := by
    funext i
    exact OraclePosterior.override_unseen _ _ _ _ (unused i)
  rw [posterior]
  simp only [eq]
  let reindex := fun (v : World) c => v (ρ c)
  have hm : Measurable reindex := Measurable.of_eval fun c => measurable_pi_apply (ρ c)
  have hl : law.map reindex = law := by
    unfold law reindex
    rw [Measure.map_infinitePi_infinitePi_of_inj inj]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have le := Measure.le_map_apply (μ := law) hm.aemeasurable {v | success cut allowed (observe x y t v)}
  rw [hl] at le
  exact le.trans (joint x y t cut fits allowed)

open OracleHistoryCharge ObservationReplay NativeTranscript
abbrev Log (A : Type) := A × List Observation

/-- Only charge the joint probability on fresh histories. A prior query
cannot silently earn a second grinding factor. The nonce, inputs and
allowed set can all depend on the full preceding execution. -/
theorem adaptive (ρ : Coordinate → Coordinate) (inj : Function.Injective ρ)
    {A : Type} {past : World → Execution A} (replay : Replayable past)
    (x y : Log A → Input) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Log A → Finset (Fin (2^bits))) (n : ℕ)
    (cap : ∀ w, (allowed (past w).run).card ≤ n) :
    law {w | (∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2) ∧
      success cut (allowed (past w).run)
        (observe (x (past w).run) (y (past w).run) t (fun c => w (ρ c)))} ≤
      ENNReal.ofReal (budget cut t bits n : ℝ) := by
  let _inst := histories_countable replay
  let e := {w | (∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2) ∧
      success cut (allowed (past w).run)
        (observe (x (past w).run) (y (past w).run) t (fun c => w (ρ c)))}
  let b := ENNReal.ofReal (budget cut t bits n : ℝ)
  have localBound (h : Histories past) : law (fiber past h ∩ e) ≤ law (fiber past h) * b := by
    obtain ⟨h,w,rfl⟩ := h
    unfold fiber
    rw [fiber_eq_assignment replay w]
    by_cases hu : ∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2
    · refine (measure_mono ?_).trans ((fresh_joint ρ inj _ _ t cut fits
        (allowed (past w).run) _ w hu).trans ?_)
      · rintro v ⟨ha,hv⟩
        have same := replay_of_same replay w v ha
        exact ⟨ha, by simpa only [same, Set.mem_ofPred_eq] using hv.2⟩
      · apply mul_le_mul_of_nonneg_left _ bot_le
        apply WhirRomSecurity.ofReal_rat_le_of_le
        unfold budget
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap w)) (by positivity)) _) (by positivity)
    · have he : assignment (footprint (past w).run.2) w ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨ha,hv⟩
        exact hu (by simpa only [replay_of_same replay w v ha] using hv.1)
      rw [he, measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber past h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber past h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber past h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint past)
                    (OracleHistoryCharge.fiber_measurable replay), fibers_cover, measure_univ, one_mul]

abbrev Nonce := NativeUsizeMessage.Usize
abbrev Seed := Input × Transcript

def seedPhase (tr : Transcript) (w : World) :=
  challengeBytes w tr (utf8 "WHIR PoW seed v1") 32

def powInput (s : Seed) (nonce : Nonce) : Input :=
  utf8 "WHIR-POW-v2" ++ s.1 ++ TranscriptFrame.littleEndian 8 nonce.val

def afterNonce (s : Seed) (nonce : Nonce) : Transcript :=
  appendBytes s.2 (utf8 "WHIR PoW nonce v1") (NativeUsizeMessage.encode nonce)

def queryInput (s : Seed) (nonce : Nonce) (t : ℕ) : Input :=
  requestInput (afterNonce s nonce) (utf8 "WHIR coset queries v1") (t * 8)

theorem seed_replay (tr : Transcript) : Replayable (seedPhase tr) :=
  OracleProgram.run_replay (NativeTranscriptProgram.challengeBytes tr (utf8 "WHIR PoW seed v1") 32)

theorem seed_fresh (tr : Transcript) (w : World) (nonce : Nonce) (t : ℕ) :
    ∀ i, coord (powInput (seedPhase tr w).run.1 nonce)
      (queryInput (seedPhase tr w).run.1 nonce t) t i ∉ footprint (seedPhase tr w).run.2 := by
  have ne : queryInput (seedPhase tr w).run.1 nonce t ≠ requestInput tr (utf8 "WHIR PoW seed v1") 32 := by
    intro he
    have len := congrArg List.length he
    unfold queryInput afterNonce requestInput appendBytes seedPhase absorb at len
    simp only [challenge_state, requestInput, absorb, List.length_append,
      TranscriptFrame.encode_length] at len
    omega
  intro i
  unfold seedPhase
  rw [challenge_observations]
  cases i <;> simp [footprint, coordinates, coord]
  exact fun _ h => ne h.symm

/-- The ordered positions used by sample_indices, including duplicate draws.
Unlike challenge_indices, WHIR does not append an index-domain frame. -/
def positions (s : Seed) (nonce : Nonce) (bits t : ℕ) (w : World) : List ℕ :=
  NativeIndexRequest.ordered (2^bits) t
    (challengeBytes w (afterNonce s nonce) (utf8 "WHIR coset queries v1") (t*8)).run.1.1

theorem positions_eq (s : Seed) (nonce : Nonce) (bits t : ℕ) (w : World) :
    positions s nonce bits t w =
    (List.ofFn (typedDraws bits t
      (raw (observe (powInput s nonce) (queryInput s nonce t) t w)))).map Fin.val := by
  change NativeIndexRequest.ordered _ _ (List.ofFn (block w (queryInput s nonce t) 0 (t*8))) = _
  rw [NativeIndexRequest.ordered_ofFn]
  have eq : block w (queryInput s nonce t) 0 (t*8) =
      raw (observe (powInput s nonce) (queryInput s nonce t) t w) := by
    funext i
    simp [block, shake, raw, observe, coord]
  rw [eq]

/-- One trial from a fixed transcript. The nonce and agreement set may
depend on the seed. Prior external oracle probes require adaptive above. -/
theorem trial (tr : Transcript) (nonce : Seed → Nonce) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Seed → Finset (Fin (2^bits))) (n : ℕ)
    (cap : ∀ s, (allowed s).card ≤ n) :
    law {w | let s := (seedPhase tr w).run.1
             powPass cut (sha512 w (powInput s (nonce s))) ∧
             ∀ j ∈ positions s (nonce s) bits t w, j ∈ (allowed s).image Fin.val} ≤
      ENNReal.ofReal (budget cut t bits n : ℝ) := by
  refine (measure_mono ?_).trans (adaptive id Function.injective_id (seed_replay tr)
    (fun p => powInput p.1 (nonce p.1)) (fun p => queryInput p.1 (nonce p.1) t)
    t cut fits (fun p => allowed p.1) n (fun w => cap _))
  rintro w ⟨hp,hq⟩
  refine ⟨seed_fresh tr w _ t, hp, ?_⟩
  rw [positions_eq] at hq
  intro i
  have mem := hq _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp mem
  exact (Fin.ext he : a = _) ▸ ha

/-- Reordering and deduplicating opened leaves cannot improve the event
that every sampled position belongs to a fixed agreement set. -/
theorem unique_iff (xs : List ℕ) (a : Finset ℕ) :
    (∀ j ∈ (xs.mergeSort).dedup, j ∈ a) ↔ (∀ j ∈ xs, j ∈ a) := by
  simp

/-- Every fully agreeing coset contributes all of its lanes to the
coordinate agreement count, for any bijective layout. -/
def whole {N : ℕ} (lanes : ℕ)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N)) :
    Finset (Fin (2^bits)) :=
  Finset.univ.filter fun j => ∀ k, layout (j,k) ∈ agree

theorem whole_count {N lanes : ℕ} (layout : Fin (2^bits) × Fin lanes ≃ Fin N)
    (agree : Finset (Fin N)) : (whole lanes layout agree).card * lanes ≤ agree.card := by
  have h : ((whole lanes layout agree) ×ˢ (Finset.univ : Finset (Fin lanes))).card ≤
      agree.card := by
    apply Finset.card_le_card_of_injOn layout
    · rintro ⟨j,k⟩ h
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2 k
    · exact layout.injective.injOn
  simpa using h

theorem whole_fraction {N lanes : ℕ} (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N)) :
    ((whole lanes layout agree).card : ℚ) / 2^bits ≤ (agree.card : ℚ) / N := by
  have size : 2^bits * lanes = N := by
    simpa using Fintype.card_congr layout
  subst N
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm ((2 : ℚ)^bits), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast whole_count layout agree) (by positivity)

/-- The agreement term used in the WHIR round budget for a single trial
on a fixed far word. No independence is assumed between the nonce and seed. -/
theorem far_trial {N lanes : ℕ} (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N))
    (agr : ℚ) (far : (agree.card : ℚ) / N ≤ agr)
    (tr : Transcript) (nonce : Seed → Nonce) (t : ℕ) (fits : bits ≤ 64)
    (b : ℕ) (grinding : b = 17 ∨ b = 18) :
    law {w | let s := (seedPhase tr w).run.1
             powPass (2^(24-b)) (sha512 w (powInput s (nonce s))) ∧
             ∀ j ∈ (positions s (nonce s) bits t w).mergeSort.dedup,
               j ∈ (whole lanes layout agree).image Fin.val} ≤
      ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  simp only [unique_iff]
  refine (trial tr nonce t _ fits (fun _ => whole lanes layout agree) _ (fun _ => le_rfl)).trans ?_
  apply WhirRomSecurity.ofReal_rat_le_of_le
  unfold budget
  have eq : ((2^(24-b) : ℕ) : ℚ) / 256^3 = 1 / ((2^b : ℕ) : ℚ) := by
    rcases grinding with rfl | rfl <;> norm_num
  rw [eq, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((whole_fraction pos layout agree).trans far) _) (by positivity)

end
end FormalProof4FHE.HasteBoots.WhirJointQueries
