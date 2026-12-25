module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkFocus
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSurvival

@[expose] public section
/-! A stopped first exposure can reveal a successful PoW digest only
with its original uniform probability, even if it is a partial read. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkPrior
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirMerkleCache (cut cut_le cut_stable exists_cut hit cache)
open WhirHonestWorkSurvival (Known charge measurable)
open WhirSharedMachine (first history seen)
open WhirHonestWorkFocus (time relevant count)
open WhirMachinePrefixes (powPass pow_card)
open scoped Classical
noncomputable section

set_option maxRecDepth 8000
variable {S A : Type} (step : S → OracleMachine.Command S A) (s : S)
    (q t : ℕ)

def win (xs : List Observation) (w : World) :=
  ∃ x ∈ WhirHonestQueryRank.inputs (relevant t) xs, powPass 128 (block w x 0 64)

def targets : Finset Digest := Finset.univ.filter (powPass 128)

def attempt (j : ℕ) : Set World := {w | let i := time step s q t j w
  i < q ∧ w ∈ hit step s i (fun _ => targets)}

set_option exponentiation.threshold 512 in
theorem chargeOne (j : ℕ) : law (attempt step s q t j) ≤ 1 / 2^17 := by
  let B (i : Fin q) := {w | time step s q t j w = i.val}
  have known (i : Fin q) : Known step s i (B i) := by
    intro u v eq
    constructor
    · intro hv
      exact (cut_stable step s _ q i v u eq.symm (le_of_eq hv)).trans hv
    · intro hu
      exact (cut_stable step s _ q i u v eq (le_of_eq hu)).trans hu
  have disj : Pairwise (fun i k => Disjoint (B i) (B k)) := by
    intro i k ne
    exact Set.disjoint_left.mpr fun _ hi hk => ne (Fin.ext (Eq.trans (Eq.symm hi) hk))
  have total : ∑ i, law (B i) ≤ 1 := by
    have eq := measure_iUnion (μ := law) disj (fun i => measurable step s i (B i) (known i))
    rw [tsum_fintype] at eq
    rw [← eq]
    exact prob_le_one
  let e (i : Fin q) := B i ∩ hit step s i (fun _ => targets)
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · rintro w ⟨lt,h⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,lt⟩,rfl,h⟩
  have part (i : Fin q) : law (e i) ≤ law (B i) * (1/2^17) := by
    have size := pow_card 128 targets (fun _ h => (Finset.mem_filter.mp h).2)
    refine (charge step s i _ _ (known i) (fun _ => targets) (fun _ => size)
      (fun _ _ _ => rfl)).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    apply le_of_eq
    rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness)]
    norm_num
  refine (Finset.sum_le_sum (fun i _ => part i)).trans ?_
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right total (by positivity : (0 : ENNReal) ≤ 1/2^17)

theorem earlier (i : ℕ) (le : i ≤ q) (w : World) (j : ℕ)
    (lt : time step s i t j w < i) : time step s q t j w = time step s i t j w := by
  let stop := WhirHonestQueryRank.stop step (relevant t) j
  have found := (Nat.find_spec (exists_cut step s stop i w)).resolve_left lt.ne
  have a : time step s q t j w ≤ time step s i t j w :=
    Nat.find_min' (exists_cut step s stop q w) (.inr found)
  have b := (Nat.find_spec (exists_cut step s stop q w)).resolve_left
    (lt_of_le_of_lt a (lt.trans_le le)).ne
  exact a.antisymm (Nat.find_min' (exists_cut step s stop i w) (.inr b))

theorem reached (i : ℕ) (le : i ≤ q) (w : World)
    (yes : win t (history step i s w).2 w) :
    ∃ j < count step s i t w, w ∈ attempt step s q t j := by
  obtain ⟨x,hx,pow⟩ := yes
  obtain ⟨seenX,matchX⟩ := (WhirHonestQueryRank.member step s (relevant t) i w x).mp hx
  obtain ⟨j,lt,eq,firstX⟩ := WhirHonestQueryRank.locate step s (relevant t) i w x matchX seenX
  have unseen := WhirStoppedCache.unseen step s i x w
  have small : time step s i t j w < i := by
    refine lt_of_le_of_ne (cut_le step s _ _ _) ?_
    intro he
    rw [← (show time step s i t j w = _ from eq),he,seenX] at unseen
    contradiction
  refine ⟨j,lt,?_⟩
  change time step s q t j w < q ∧ w ∈ hit step s (time step s q t j w) _
  rw [earlier step s q t i le w j small]
  exact ⟨small.trans_le le,x,by rw [show time step s i t j w = _ from eq]; exact unseen,firstX,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pow⟩⟩

def prior (j : ℕ) : Set World := {w | let i := time step s q t j w
  i < q ∧ win t (history step i s w).2 w}

theorem mass (j : ℕ) : law (prior step s q t j) ≤ (j : ENNReal) * (1/2^17) := by
  let e (i : Fin j) := attempt step s q t i
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · rintro w ⟨lt,yes⟩
    have stop := (Nat.find_spec (exists_cut step s
      (WhirHonestQueryRank.stop step (relevant t) j) q w)).resolve_left lt.ne
    obtain ⟨k,hk,hit⟩ := reached step s q t _ lt.le w yes
    have eq : count step s (time step s q t j w) t w = j := stop.1
    exact Set.mem_iUnion.mpr ⟨⟨k,hk.trans_eq eq⟩,hit⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i : Fin j => fun _ => chargeOne step s q t i)

theorem stable (j m : ℕ) (u v : World)
    (eq : (WhirHonestWorkFocus.stopped step s q t j m v).run =
      (WhirHonestWorkFocus.stopped step s q t j m u).run) :
    v ∈ prior step s q t j ↔ u ∈ prior step s q t j := by
  have he : time step s q t j v = time step s q t j u := congrArg (fun z => z.1.1) eq
  have h : (WhirMerkleCache.past step s (time step s q t j v) v).run =
      (WhirMerkleCache.past step s (time step s q t j u) u).run := congrArg (fun z => z.1.2.1) eq
  rw [he] at h
  obtain ⟨hl,hc⟩ := WhirMerkleCache.stable step s le_rfl u v h
  simp only [prior,Set.mem_ofPred_eq,he,hl,win]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have seenX := ((WhirHonestQueryRank.member step s (relevant t) _ u x).mp hx).1
  have hit := (WhirMerkleCache.cache_eq step s _ u x _).mpr ⟨seenX,rfl⟩
  rw [← hc] at hit
  rw [((WhirMerkleCache.cache_eq step s _ v x _).mp hit).2]

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkPrior
