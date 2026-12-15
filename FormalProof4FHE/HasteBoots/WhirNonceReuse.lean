module
public import FormalProof4FHE.HasteBoots.WhirNonceInflation

@[expose] public section
/-! Count distinct shared coordinates through the first hit. An
incompatible branch contributes zero even if it reads many shared bytes. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceReuse
open InputIndexedOracle MeasureTheory
open OraclePosterior (override override_unseen old_independent_override)
open WhirLogSelection (Case Trace seen chosen record)
open WhirPreludeCases (logs tape)
open WhirAuxFinish (cell)
open WhirAdaptiveNonce (Plan grind)
open WhirAdaptiveNonceBudget (choices portion posterior)
open WhirNonceInflation (prior)
open WhirNonceRisk (win)
open WhirNonceOverlap (test)
open WhirPowRetries (cycle)
open WhirJointQueries (Seed)
open scoped Classical
noncomputable section

theorem local_mass (e : Set World) (me : MeasurableSet e) (u : Finset Coordinate)
    (r : Trace) (k : ℕ) (same : override (seen r \ u) (fun _ => 0) ⁻¹' e = e)
    (limit : (e ∩ cell r).Nonempty → (seen r ∩ u).card ≤ k) :
    law (e ∩ cell r) ≤ law e * (256 : ENNReal)^k * law (cell r) := by
  by_cases m : (e ∩ cell r).Nonempty
  · let v := seen r \ u
    let a : Set (v → Byte) := {f | ∀ i, f i = tape r i}
    have eq : (fun w : World => fun i : v => w i) ⁻¹' a = assignment v (tape r) := by
      ext w
      exact ⟨fun h x hx => h ⟨x,hx⟩,fun h i => h i i.property⟩
    have h := (old_independent_override v (fun _ => 0)).measure_inter_preimage_eq_mul
      a e (Set.Finite.measurableSet (Set.toFinite _)) me
    rw [eq,same] at h
    have sub : e ∩ cell r ⊆ assignment v (tape r) ∩ e :=
      fun _ hw => ⟨fun x hx => hw.2 x (Finset.mem_sdiff.mp hx).1,hw.1⟩
    refine (measure_mono sub).trans ?_
    rw [h,mul_comm _ (law e),mul_assoc]
    apply mul_le_mul_right
    refine le_trans ?_ (mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (limit m)) _)
    have size : v.card + (seen r ∩ u).card = (seen r).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [assignment_mass,cell,assignment_mass]
    change _ ≤ _ * (256 : ENNReal)⁻¹ ^ (seen r).card
    rw [← size,pow_add,mul_comm ((256 : ENNReal) ^ _),mul_assoc,← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_pow,mul_one]
  · rw [Set.not_nonempty_iff_eq_empty.mp m,measure_empty]
    exact zero_le

def reads (b : ℕ) (s : Seed) (l : Trace) (i : ℕ) :=
  seen l ∪ (Finset.range (i+1)).biUnion fun j => (test b (cycle s) j).coords

def branch (b : ℕ) (s : Seed) (l : Trace) (i : ℕ) := win b s i ∩ cell l

theorem invariant (b : ℕ) (s : Seed) (l r : Trace) (i : ℕ) :
    override (seen r \ reads b s l i) (fun _ => 0) ⁻¹' branch b s l i = branch b s l i := by
  ext w
  let v := override (seen r \ reads b s l i) (fun _ => 0) w
  have same (x) (m : x ∈ reads b s l i) : v x = w x :=
    override_unseen _ _ _ _ (fun h => (Finset.mem_sdiff.mp h).2 m)
  have hit (j : ℕ) (hj : j ≤ i) :
      v ∈ WhirNonceSelector.hit b (cycle s) j ↔ w ∈ WhirNonceSelector.hit b (cycle s) j := by
    have eq (x) (hx : x ∈ (test b (cycle s) j).coords) : v x = w x :=
      same x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hx⟩))
    exact ⟨fun h x hx => eq x hx ▸ h x hx,fun h x hx => (eq x hx).symm ▸ h x hx⟩
  have mem : v ∈ cell l ↔ w ∈ cell l := by
    have eq (x) (hx : x ∈ seen l) := same x (Finset.mem_union_left _ hx)
    exact ⟨fun h x hx => (eq x hx).symm.trans (h x hx),fun h x hx => (eq x hx).trans (h x hx)⟩
  change (WhirNonceSelector.first b (cycle s) i v ∧ v ∈ cell l) ↔
    WhirNonceSelector.first b (cycle s) i w ∧ w ∈ cell l
  rw [mem,WhirNonceSelector.first,WhirNonceSelector.first,hit i le_rfl]
  exact and_congr (and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun h => not_congr (hit j h.le)) Iff.rfl

variable {A : Type} (p : OracleProgram.Program A) (plan : A → Plan) (q : Trace → ℕ)

def limited (c : Case) (r : Trace) (k : ℕ) :=
  ∀ l ∈ logs (record p), let a := plan (chosen p l); ∀ i ∈ WhirNonceGrouping.indices a.pick (min (q l) (2^64)) c,
      (branch a.bits a.seed l i ∩ cell r).Nonempty →
        (seen r ∩ reads a.bits a.seed l i).card ≤ k

theorem of_branch (c : Case) (r : Trace) (hr : r ∈ logs (c.withMode true).verifier)
    (factor : ENNReal)
    (bound : ∀ l ∈ logs (record p), let a := plan (chosen p l);
      ∀ i ∈ WhirNonceGrouping.indices a.pick (min (q l) (2^64)) c, i < 2^64 →
        law (branch a.bits a.seed l i ∩ cell r) ≤ law (branch a.bits a.seed l i) * factor * law (cell r)) :
    posterior p plan q c r ≤ prior p plan q c * factor := by
  have pos : law (cell r) ≠ 0 := by
    rw [cell,assignment_mass]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  have empty : cell [] = Set.univ := by
    ext w
    simp [cell,assignment,ObservationReplay.footprint]
  rw [← ENNReal.mul_le_mul_iff_left pos (measure_ne_top _ _),WhirAdaptiveNonceBudget.split,
    prior,posterior,empty,measure_univ,div_one,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  let a := plan (chosen p l)
  simp only [portion,WhirNonceGrouping.probability,Finset.sum_mul,List.append_nil]
  apply Finset.sum_le_sum
  intro i hi
  have lt : i < 2^64 :=
    (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le (min_le_right _ _)
  have h := bound l hl i hi lt
  unfold branch at h
  rw [Set.inter_assoc,WhirNonceJoin.pair _ _ (grind a) lt hl hr,win,
    WhirNoncePosterior.exact _ _ _ lt,WhirNonceSparse.exact _ _ _ (grind a) lt] at h
  rw [← WhirCertificateInterval.pair l [],empty,Set.inter_univ]
  exact h

theorem inflation (c : Case) (r : Trace) (hr : r ∈ logs (c.withMode true).verifier)
    (k : ℕ) (ok : limited p plan q c r k) :
    posterior p plan q c r ≤ prior p plan q c * (256 : ENNReal)^k := by
  apply of_branch p plan q c r hr
  intro l hl a i hi _
  have me : MeasurableSet (branch a.bits a.seed l i) :=
    (WhirNonceRisk.measurable _ _ _).inter (assignment_measurable _ _)
  exact local_mass _ me _ r k (invariant a.bits a.seed l r i) (ok l hl i hi)

theorem budget (k : Case → ℕ)
    (price : ∀ c ∈ choices p plan q, 256^(k c) * WhirScaledSelection.fee c ≤ 2^58)
    (ok : ∀ c ∈ choices p plan q, ∀ r ∈ logs (c.withMode true).verifier,
      limited p plan q c r (k c)) :
    WhirAdaptiveNonceBudget.budget p plan q ≤ 1 / 2^80 := by
  apply WhirNonceInflation.weighted p plan q (fun c => 256^(k c)) price
  intro c m r hr
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using inflation p plan q c r hr (k c) (ok c m r hr)

end
end FormalProof4FHE.HasteBoots.WhirNonceReuse
