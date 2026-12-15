module
public import FormalProof4FHE.HasteBoots.WhirWinnerCost
public import FormalProof4FHE.HasteBoots.WhirMinedCase

@[expose] public section
/-! Each compatible branch may use its own estimate for earlier failures.
The unconditional case fee sets the maximum selection multiplier. -/
namespace FormalProof4FHE.HasteBoots.WhirDiscountMiner
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case seen chosen record)
open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open WhirAdaptiveNonce (Plan grind)
open WhirAdaptiveNonceBudget (choices)
open WhirScaledSelection (fee)
open WhirSeededNonce (prepare setup)
open WhirJointQueries (Seed)
open WhirMinedCase (failed attempts)
open WhirNonceReuse (branch reads)
open WhirNonceDiscount (essential survival live)
open scoped Classical
noncomputable section

def capacity (c : Case) := 2^58 / max 1 (fee c)

theorem fits (c : Case) : capacity c * fee c ≤ 2^58 :=
  (Nat.mul_le_mul_left _ (le_max_right 1 (fee c))).trans (Nat.div_mul_le_self _ _)

def allowed (a : Plan) (l r : Trace) (i : ℕ) (c : Case) :=
  256^(seen r ∩ reads a.bits a.seed l i).card ≤ capacity c ∨
  (256 : ENNReal)^(seen r ∩ essential a.bits a.seed l i).card ≤
    survival a.bits a.seed l r i * capacity c ∨
  (256 : ENNReal)^(seen r ∩ seen l).card * 2^a.bits ≤
    survival a.bits a.seed l r i * capacity c

theorem counted (a : Plan) (l r : Trace) (i : ℕ) (c : Case)
    (free : ∀ j ∈ live a.bits a.seed l r i,
      Disjoint (WhirNonceOverlap.test a.bits (WhirPowRetries.cycle a.seed) j).coords (seen l))
    (count : (live a.bits a.seed l r i).card ≤ 2^(a.bits-1))
    (size : 2 * 256^(seen r ∩ essential a.bits a.seed l i).card ≤ capacity c) :
    allowed a l r i c := by
  refine Or.inr (Or.inl ?_)
  have h := WhirNonceDiscount.counted a.bits a.seed l r i (grind a) free count
  have le := Nat.cast_le (α := ENNReal) |>.mpr size
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at le
  refine le_trans ?_ (mul_le_mul_right le _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left zero_le h

theorem full_winner (a : Plan) (l r : Trace) (i : ℕ) (c : Case)
    (free : ∀ j ∈ live a.bits a.seed l r i,
      Disjoint (WhirNonceOverlap.test a.bits (WhirPowRetries.cycle a.seed) j).coords (seen l))
    (count : (live a.bits a.seed l r i).card ≤ 2^(a.bits-1))
    (size : 2 * (256^(seen r ∩ seen l).card * 2^a.bits) ≤ capacity c) :
    allowed a l r i c := by
  refine Or.inr (Or.inr ?_)
  have h := WhirNonceDiscount.counted a.bits a.seed l r i (grind a) free count
  have le := Nat.cast_le (α := ENNReal) |>.mpr size
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at le
  refine le_trans ?_ (mul_le_mul_right le _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left zero_le h

theorem enough {c : Case} {q : ℕ} {mult : ℕ} (ok : WhirScaledPool.eligible q false c)
    (rate : mult * WhirScaledPrice.units q false ≤ 2^58) :
    mult ≤ capacity c := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < max 1 (fee c))).mpr
  exact (Nat.mul_le_mul_left _ (max_le (by unfold WhirScaledPrice.units; omega)
    (WhirScaledPool.each ok))).trans rate

theorem rates (c : Case) :
    (WhirScaledPool.eligible (2^45) false c → 2 * 256^0 ≤ capacity c) ∧
    (WhirScaledPool.eligible (2^37) false c → 2 * 256^1 ≤ capacity c) ∧
    (WhirScaledPool.eligible (2^29) false c → 2 * 256^2 ≤ capacity c) ∧
    (WhirScaledPool.eligible (2^21) false c → 2 * 256^3 ≤ capacity c) := by
  refine ⟨fun h => enough h ?_,fun h => enough h ?_,fun h => enough h ?_,fun h => enough h ?_⟩
  all_goals decide +kernel

theorem winning_rates (c : Case) :
    (WhirScaledPool.eligible (2^28) false c → 2 * (256^0 * 2^17) ≤ capacity c) ∧
    (WhirScaledPool.eligible (2^27) false c → 2 * (256^0 * 2^18) ≤ capacity c) := by
  exact ⟨fun h => enough h (by decide +kernel),fun h => enough h (by decide +kernel)⟩


open WhirMerkleCache (keys)
open WhirInputSwitch (key observed)
open WhirPowRetries (cycle)
open WhirNonceSparse (touched member_through)

/-- A sparse trace test independent of which nonce wins. -/
theorem inputs (a : Plan) (l r : Trace) (i : ℕ) (hi : i < 2^64) (c : Case)
    (dis : Disjoint (keys r).toFinset (keys l).toFinset)
    (count : (touched a.bits a.seed r (2^64)).card ≤ 2^(a.bits-1))
    (ok : WhirScaledPool.eligible (if a.pow18 then 2^27 else 2^28) false c) :
    allowed a l r i c := by
  apply full_winner
  · intro j m
    have h := ((member_through a.bits a.seed r hi.le).mp (Finset.mem_filter.mp m).1).2
    obtain ⟨x,hx,mx⟩ := Finset.not_disjoint_iff.mp h
    apply Finset.disjoint_left.mpr
    intro y hy my
    have eq : key x = key y := by
      obtain ⟨_,rfl⟩ := WhirAdaptiveInputs.pow_local _ _ x hx
      obtain ⟨_,rfl⟩ := WhirAdaptiveInputs.pow_local _ _ y hy
      rfl
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr (observed r x mx))
      (eq.symm ▸ List.mem_toFinset.mpr (observed l y my))
  · refine (Finset.card_le_card ?_).trans count
    intro j m
    obtain ⟨lt,h⟩ := (member_through a.bits a.seed r hi.le).mp (Finset.mem_filter.mp m).1
    exact (member_through _ _ _ le_rfl).mpr ⟨lt.trans hi,h⟩
  · have empty : Disjoint (seen r) (seen l) := Finset.disjoint_left.mpr fun x hr hl =>
      Finset.disjoint_left.mp dis (List.mem_toFinset.mpr (observed r x hr))
        (List.mem_toFinset.mpr (observed l x hl))
    rw [Finset.disjoint_iff_inter_eq_empty.mp empty,Finset.card_empty,Plan.bits]
    split
    next h => exact (winning_rates c).2 (by simpa only [h,↓reduceIte] using ok)
    next h => exact (winning_rates c).1 (by simpa only [ite_eq_right h] using ok)

variable {B : Type} (u : OracleProgram.Program B) (plan : B → Plan) (q : Trace → ℕ)

def check := ∀ c ∈ choices u plan q, ∀ r ∈ logs (c.withMode true).verifier,
  ∀ l ∈ logs (record u), let a := plan (chosen u l);
    ∀ i ∈ WhirNonceGrouping.indices a.pick (min (q l) (2^64)) c,
      (branch a.bits a.seed l i ∩ cell r).Nonempty → allowed a l r i c

theorem check_inputs
    (localTest : ∀ l ∈ logs (record u), let a := plan (chosen u l);
      ∀ c ∈ WhirNonceGrouping.choices a.pick (min (q l) (2^64)),
        WhirScaledPool.eligible (if a.pow18 then 2^27 else 2^28) false c ∧
        ∀ r ∈ logs (c.withMode true).verifier, Disjoint (keys r).toFinset (keys l).toFinset ∧
          (touched a.bits a.seed r (2^64)).card ≤ 2^(a.bits-1)) :
    check u plan q := by
  intro c _ r hr l hl a i hi _
  obtain ⟨m,eq⟩ := Finset.mem_filter.mp hi
  obtain ⟨ok,all⟩ := localTest l hl c (Finset.mem_image.mpr ⟨i,m,eq⟩)
  exact inputs a l r i ((Finset.mem_range.mp m).trans_le (min_le_right _ _)) c
    (all r hr).1 (all r hr).2 ok

theorem budget (ok : check u plan q) : WhirAdaptiveNonceBudget.budget u plan q ≤ 1 / 2^80 := by
  apply WhirNonceInflation.weighted u plan q capacity (fun c _ => fits c)
  intro c m r hr
  apply WhirNonceReuse.of_branch u plan q c r hr
  intro l hl a i hi lt
  by_cases both : (branch a.bits a.seed l i ∩ cell r).Nonempty
  · rcases ok c m r hr l hl i hi both with old|new|full
    · have me : MeasurableSet (branch a.bits a.seed l i) :=
        (WhirNonceRisk.measurable _ _ _).inter (assignment_measurable _ _)
      have le := Nat.cast_le (α := ENNReal) |>.mpr old
      rw [Nat.cast_pow,Nat.cast_ofNat] at le
      exact (WhirNonceReuse.local_mass _ me _ _ _ (WhirNonceReuse.invariant _ _ _ _ _)
        (fun _ => le_rfl)).trans (mul_le_mul_left (mul_le_mul_right le _) _)
    · exact WhirNonceDiscount.bound _ _ _ _ _ lt _ _ le_rfl new
    · exact WhirWinnerCost.bound _ _ _ _ _ lt (grind a) (both.mono Set.inter_subset_left) _ full
  · rw [Set.not_nonempty_iff_eq_empty.mp both,measure_empty]
    exact zero_le

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

theorem prefix_risk (limit : Trace → ℕ)
    (ok : check (prepare p tr) (setup mode pick) limit) :
    law (failed p tr mode pick (attempts p tr limit)) ≤ 1 / 2^80 :=
  WhirMinedCase.prefix_risk p tr mode pick limit (budget _ _ _ ok)

theorem lifetime (fuel : World → ℕ)
    (ok : check (prepare p tr) (setup mode pick) (fun _ => 2^64)) :
    law (failed p tr mode pick fuel) ≤ 1 / 2^80 := by
  refine (measure_mono (WhirMinedCase.subset p tr mode pick fuel)).trans ?_
  rw [WhirSeededNonce.exact]
  exact (WhirAdaptiveNonceBudget.bound _ _ _).trans (budget _ _ _ ok)

end
end FormalProof4FHE.HasteBoots.WhirDiscountMiner
