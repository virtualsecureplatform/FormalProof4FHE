module
public import FormalProof4FHE.HasteBoots.WhirLifetimeSearch
public import FormalProof4FHE.HasteBoots.WhirNonceSearch

@[expose] public section
/-! Lifetime proof-of-work search and exact retry laws for deterministic
input schedules on the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirPowRetries
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirSharedMachine (shared)
open WhirMachinePrefixes (powPass)
open WhirAdaptiveInputs (powTest pow_local pow_hit)
open WhirSearchWork (nominate separate small_rate exact_rate)
open WhirSearchSurvival (avoid factor avoid_measurable)
open WhirLifetimeSearch (output eventual work)
open WhirJointQueries (Seed Nonce powInput)
open OracleMachine (Command)
open scoped Classical
noncomputable section

def passed {S : Type} (step : S → Command S Input) (start : S) (b : ℕ) : Set World :=
  {w | ∃ q x, output step start q w = .inr x ∧ powPass (2^(24-b)) (sha512 (shared w) x)}

theorem work_lower {S : Type} (step : S → Command S Input) (start : S)
    (b : ℕ) (grind : b = 17 ∨ b = 18) :
    law (passed step start b) * 2^b ≤
      ∫⁻ w, work step start nominate (powTest (2^(24-b))) w ∂law := by
  have eq : passed step start b = eventual step start nominate (powTest (2^(24-b))) := by
    ext w
    rw [WhirLifetimeSearch.eventual_iff]
    simp [passed,nominate,pow_hit]
  have h := WhirLifetimeSearch.expected step start nominate _ _ (fun x => (exact_rate b grind x).le)
  rw [← eq,one_div,← div_eq_mul_inv] at h
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mp h

variable (b : ℕ) (schedule : ℕ → Input)

def scan : ℕ ⊕ Input → Command (ℕ ⊕ Input) Input
  | .inl i => .hash (schedule i) fun d =>
    if powPass (2^(24-b)) d then .inr (schedule i) else .inl (i+1)
  | .inr x => .done x

def pending (q : ℕ) : Set World :=
  {w | ¬ ∃ x, output (scan b schedule) (.inl 0) q w = .inr x}

def attempts (q : ℕ) := (Finset.range q).image schedule

theorem finished (x : Input) (q : ℕ) (w : World) :
    output (scan b schedule) (.inr x) q w = .inr x := by
  cases q <;> rfl

theorem advance (i q : ℕ) (w : World) :
    output (scan b schedule) (.inl i) (q+1) w =
      output (scan b schedule)
        (if powPass (2^(24-b)) (sha512 (shared w) (schedule i)) then
          .inr (schedule i) else .inl (i+1)) q w := rfl

theorem result (q i : ℕ) (w : World) :
    ((∃ x, output (scan b schedule) (.inl i) q w = .inr x) ↔
      ∃ j < q, w ∈ (powTest (2^(24-b)) (schedule (i+j))).hit) ∧
    ∀ x, output (scan b schedule) (.inl i) q w = .inr x →
      powPass (2^(24-b)) (sha512 (shared w) x) := by
  induction q generalizing i with
  | zero =>
    rw [show output (scan b schedule) (.inl i) 0 w = .inl (.inl i) from rfl]
    simp
  | succ q ih =>
    rw [advance]
    split
    next pass =>
      rw [finished]
      refine ⟨⟨fun _ => ⟨0,Nat.zero_lt_succ _,(pow_hit _ _ _).mpr pass⟩,
        fun _ => ⟨_,rfl⟩⟩,?_⟩
      rintro x eq
      exact Sum.inr.inj eq ▸ pass
    next miss =>
      refine ⟨(ih (i+1)).1.trans ?_,(ih (i+1)).2⟩
      constructor
      · rintro ⟨j,h,m⟩
        exact ⟨j+1,Nat.succ_lt_succ h,by rwa [show i+(j+1) = i+1+j by omega]⟩
      · rintro ⟨j,h,m⟩
        cases j with
        | zero => exact (miss ((pow_hit _ _ _).mp m)).elim
        | succ j =>
          exact ⟨j,Nat.lt_of_succ_lt_succ h,by rwa [show i+1+j = i+j.succ by omega]⟩

theorem pending_eq (q : ℕ) :
    pending b schedule q = avoid (powTest (2^(24-b))) (attempts schedule q) := by
  ext w
  change (¬ ∃ x, output (scan b schedule) (.inl 0) q w = .inr x) ↔ _
  rw [(result b schedule q 0 w).1]
  simp [avoid,attempts]

def miss (b : ℕ) : ENNReal := 1 - 1 / 2^b

theorem failures (grind : b = 17 ∨ b = 18) (s : Finset Input) :
    law (avoid (powTest (2^(24-b))) s) = miss b ^ s.card := by
  have h (x : Input) : law (powTest (2^(24-b)) x).hitᶜ = miss b := by
    rw [prob_compl_eq_one_sub (WhirSearchSurvival.measurable _),exact_rate b grind]
    rfl
  simpa using factor _ (separate _ (pow_local _)) _ h s Set.univ MeasurableSet.univ (by simp)

theorem tail (grind : b = 17 ∨ b = 18) (q : ℕ) :
    law (pending b schedule q) = miss b ^ (attempts schedule q).card := by
  rw [pending_eq,failures b grind]

theorem never_eq :
    (passed (scan b schedule) (.inl 0) b)ᶜ = ⋂ q, pending b schedule q := by
  ext w
  rw [Set.mem_compl_iff,Set.mem_iInter]
  constructor
  · rintro no q ⟨x,h⟩
    exact no ⟨q,x,h,(result b schedule q 0 w).2 x h⟩
  · rintro no ⟨q,x,h,_⟩
    exact no q ⟨x,h⟩

theorem infinite (grind : b = 17 ∨ b = 18)
    (many : ∀ n, ∃ q, n ≤ (attempts schedule q).card) :
    law (passed (scan b schedule) (.inl 0) b)ᶜ = 0 := by
  have lt : miss b < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by rw [one_div]; exact ENNReal.inv_ne_zero.mpr (by finiteness))
  rw [never_eq]
  apply le_antisymm _ zero_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt)
  intro n
  obtain ⟨q,hq⟩ := many n
  refine (measure_mono (Set.iInter_subset _ q)).trans ?_
  rw [tail b schedule grind]
  exact pow_le_pow_of_le_one zero_le lt.le hq

def requests (w : World) : ENNReal :=
  ∑' q, (pending b schedule q).indicator (fun _ => (1 : ENNReal)) w

theorem mean (grind : b = 17 ∨ b = 18) :
    (∫⁻ w, requests b schedule w ∂law) = ∑' q, miss b ^ (attempts schedule q).card := by
  have m (q) : MeasurableSet (pending b schedule q) := by
    rw [pending_eq]
    exact avoid_measurable _ _
  unfold requests
  rw [lintegral_tsum (fun q => (measurable_const.indicator (m q)).aemeasurable)]
  apply tsum_congr
  intro q
  rw [lintegral_indicator_const (m q),one_mul,tail b schedule grind]

theorem fresh (grind : b = 17 ∨ b = 18) (inj : Function.Injective schedule) :
    law (passed (scan b schedule) (.inl 0) b)ᶜ = 0 ∧
      (∫⁻ w, requests b schedule w ∂law) = 2^b := by
  have card (q) : (attempts schedule q).card = q := by
    rw [attempts,Finset.card_image_of_injective _ inj,Finset.card_range]
  refine ⟨infinite b schedule grind (fun n => ⟨n,(card n).ge⟩),?_⟩
  rw [mean b schedule grind]
  simp only [card,ENNReal.tsum_geometric]
  rw [miss,ENNReal.sub_sub_cancel ENNReal.one_ne_top (small_rate b grind).le,one_div,inv_inv]

/-- Cycling over a fixed seed can never recover on a tape where
every one of the 64-bit nonces fails. -/
def cycle (s : Seed) (i : ℕ) := powInput s ⟨i % 2^64,Nat.mod_lt _ (by positivity)⟩

theorem exhausted (s : Seed) :
    (passed (scan b (cycle s)) (.inl 0) b)ᶜ =
      avoid (powTest (2^(24-b))) (Finset.univ.image (powInput s)) := by
  rw [never_eq]
  ext w
  constructor
  · intro h
    apply Set.mem_iInter₂.mpr
    intro x hx
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
    have he : cycle s n.val = powInput s n :=
      congrArg (powInput s) (Fin.ext (Nat.mod_eq_of_lt n.isLt))
    have a := Set.mem_iInter.mp h (n.val+1)
    rw [pending_eq] at a
    exact Set.mem_iInter₂.mp a _ (Finset.mem_image.mpr
      ⟨n.val,Finset.mem_range.mpr (Nat.lt_succ_self _),he⟩)
  intro h
  apply Set.mem_iInter.mpr
  intro q
  rw [pending_eq]
  apply Set.mem_iInter₂.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Set.mem_iInter₂.mp h _ (Finset.mem_image.mpr
    ⟨⟨i % 2^64,Nat.mod_lt _ (by positivity)⟩,Finset.mem_univ _,rfl⟩)

theorem cycle_failure (grind : b = 17 ∨ b = 18) (s : Seed) :
    law (passed (scan b (cycle s)) (.inl 0) b)ᶜ = miss b ^ (2^64 : ℕ) := by
  rw [exhausted,failures b grind,Finset.card_image_of_injective _ (WhirNonceSearch.pow_inj s),
    Finset.card_univ,Fintype.card_fin]

theorem positive (grind : b = 17 ∨ b = 18) (s : Seed) :
    0 < law (passed (scan b (cycle s)) (.inl 0) b)ᶜ := by
  rw [cycle_failure b grind s]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (tsub_pos_of_lt (small_rate b grind))))

theorem half (grind : b = 17 ∨ b = 18) :
    miss b ^ (2^b : ℕ) ≤ 1 / 2 := by
  have finite : miss b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top finite) (by finiteness),
    ENNReal.toReal_pow,miss,ENNReal.toReal_sub_of_le (small_rate b grind).le ENNReal.one_ne_top]
  have h := Real.one_sub_div_pow_le_exp_neg (n := 2^b) (t := 1)
    (by exact_mod_cast Nat.one_le_pow b 2 (by decide))
  have e : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa using h.trans e

theorem exhaustion_bound (grind : b = 17 ∨ b = 18) (n k : ℕ) (enough : 2^b * k ≤ n) :
    miss b ^ n ≤ 1 / 2^k := by
  refine (pow_le_pow_of_le_one zero_le (show miss b ≤ 1 from tsub_le_self) enough).trans ?_
  rw [pow_mul,one_div,ENNReal.inv_pow]
  simpa only [one_div] using pow_le_pow_left₀ zero_le (half b grind) k

theorem negligible (grind : b = 17 ∨ b = 18) (s : Seed) :
    law (passed (scan b (cycle s)) (.inl 0) b)ᶜ ≤ 1 / 2^128 := by
  rw [cycle_failure b grind]
  exact exhaustion_bound b grind _ 128 (by rcases grind with rfl | rfl <;> decide)

theorem cycle_mean (grind : b = 17 ∨ b = 18) (s : Seed) :
    (∫⁻ w, requests b (cycle s) w ∂law) = ⊤ := by
  rw [mean b _ grind]
  apply top_unique
  have inf : ∑' _ : ℕ, law (passed (scan b (cycle s)) (.inl 0) b)ᶜ = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt (positive b grind s))
  rw [← inf]
  apply tsum_le_tsum
  intro q
  dsimp only
  rw [← tail b _ grind,never_eq]
  exact measure_mono (Set.iInter_subset _ q)

theorem before_wrap (grind : b = 17 ∨ b = 18) (s : Seed) (q : ℕ) (fit : q ≤ 2^64) :
    law (pending b (cycle s) q) = miss b ^ q := by
  have inj : Set.InjOn (cycle s) ↑(Finset.range q) := by
    intro i hi j hj eq
    have e := congrArg Fin.val (WhirNonceSearch.pow_inj s eq)
    change i % 2^64 = j % 2^64 at e
    rwa [Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le fit),
      Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le fit)] at e
  rw [tail b _ grind,attempts,Finset.card_image_of_injOn inj,Finset.card_range]

theorem bounded (grind : b = 17 ∨ b = 18) (s : Seed) :
    law (pending b (cycle s) (2^b * 128)) ≤ 1 / 2^128 := by
  rw [before_wrap b grind s _ (by rcases grind with rfl | rfl <;> decide)]
  exact exhaustion_bound b grind _ 128 le_rfl

def seed (d : Fin 32 → Byte) : Seed := (List.ofFn d,⟨[],fun _ => 0⟩)

theorem representative (s : Seed) (len : s.1.length = 32) :
    ∃ d, cycle s = cycle (seed d) := by
  let d : Fin 32 → Byte := fun i => s.1.get (i.cast len.symm)
  have eq : List.ofFn d = s.1 := by
    apply List.ext_get
    · simp [len]
    intro i h₁ h₂
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  refine ⟨d,?_⟩
  funext i
  simp only [cycle,powInput,seed,eq]

/-- One exceptional set for all 32-byte seeds, even for selectors
which have already queried the grinding inputs on the same tape. -/
def any_seed (b q : ℕ) : Set World :=
  {w | ∃ s : Seed, s.1.length = 32 ∧ w ∈ pending b (cycle s) q}

theorem uniform (grind : b = 17 ∨ b = 18) (q : ℕ) (fit : q ≤ 2^64) :
    law (any_seed b q) ≤ (256 : ENNReal)^32 * miss b ^ q := by
  let bad := fun d => pending b (cycle (seed d)) q
  have sub : any_seed b q ⊆ ⋃ d, bad d := by
    rintro w ⟨s,len,h⟩
    obtain ⟨d,eq⟩ := representative s len
    rw [eq] at h
    exact Set.mem_iUnion.mpr ⟨d,h⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le law bad).trans ?_)
  simp only [bad,before_wrap b grind _ q fit,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fun,Byte,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,le_refl]

set_option exponentiation.threshold 512 in
theorem adaptive (grind : b = 17 ∨ b = 18) :
    law (any_seed b (2^b * 384)) ≤ 1 / 2^128 := by
  refine (uniform b grind _ (by rcases grind with rfl | rfl <;> decide)).trans ?_
  refine (mul_le_mul_of_nonneg_left (exhaustion_bound b grind _ 384 le_rfl) zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem transcript (grind : b = 17 ∨ b = 18) (tr : World → Transcript) :
    law {w | w ∈ pending b (cycle (WhirJointQueries.seedPhase (tr w) w).run.1) (2^b * 384)} ≤
      1 / 2^128 := by
  refine (measure_mono ?_).trans (adaptive b grind)
  intro w h
  exact ⟨(WhirJointQueries.seedPhase (tr w) w).run.1,
    challenge_length w (tr w) (utf8 "WHIR PoW seed v1") 32,h⟩

/-- The witness is independent of the order in which a prover tests the
prefix. The same exceptional set works for every transcript on a tape. -/
theorem witness (grind : b = 17 ∨ b = 18) :
    ∃ bad : Set World, law bad ≤ 1 / 2^128 ∧ ∀ w ∉ bad, ∀ s : Seed, s.1.length = 32 →
      ∃ n : Nonce, n.val < 2^b * 384 ∧
        powPass (2^(24-b)) (sha512 (shared w) (powInput s n)) := by
  refine ⟨_,adaptive b grind,?_⟩
  intro w good s len
  have accept : ∃ x, output (scan b (cycle s)) (.inl 0) (2^b * 384) w = .inr x :=
    Classical.byContradiction fun no => good ⟨s,len,no⟩
  obtain ⟨i,hi,h⟩ := (result b (cycle s) _ 0 w).1.mp accept
  rw [Nat.zero_add,pow_hit] at h
  exact ⟨⟨i % 2^64,Nat.mod_lt _ (by positivity)⟩,(Nat.mod_le _ _).trans_lt hi,h⟩

end
end FormalProof4FHE.HasteBoots.WhirPowRetries
