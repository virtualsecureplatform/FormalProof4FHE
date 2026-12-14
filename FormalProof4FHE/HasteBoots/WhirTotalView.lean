module
public import FormalProof4FHE.HasteBoots.WhirBoundaryMachine
public import FormalProof4FHE.HasteBoots.NativeFieldSuspensionRate

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTotalView
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory ProbabilityTheory Filter
open NativeFieldFuelLimit (acceptedTrials suspensionRisk request_suspended_iff)
open NativeFieldSuspensionRate (reject_le suspensionRisk_le)
open NativeFields (goldilocksModulus)
open WhirSharedMachine (shared)
open WhirPriorScalars (Request Ready View stop)
open WhirGoldFour (K basis)
open WhirRowSearch (sampled)
open scoped Classical Topology
noncomputable section

def shortage (key : Input) (n : ℕ) :=
  {w : World | acceptedTrials goldilocksModulus w key 0 (n+4) < 4}

theorem risk (key : Input) (n : ℕ) :
    law (shortage key n) = suspensionRisk goldilocksModulus (n+4) 4 := by
  let past : World → NativeTranscript.Execution Unit := fun _ => pure ()
  let w : World := fun _ => 0
  have h := NativeFieldFuelLimit.suspension_given_unseen
    (past := past) (ObservationReplay.pure_replay ()) w key goldilocksModulus 0 (n+4) 4 rfl
  have all : {other | (past other).run = (past w).run} = Set.univ := by ext; simp [past]
  rw [all,cond_univ] at h
  exact h

theorem bound (key : Input) (n : ℕ) :
    law (shortage key n) ≤ (2 : ENNReal)^4 * (2 * (1/16 : ENNReal))^n := by
  rw [risk,mul_pow,← mul_assoc,← pow_add,Nat.add_comm 4 n]
  exact (suspensionRisk_le _ _ _ n le_rfl).trans
    (mul_le_mul_right (pow_le_pow_left₀ (by positivity) (reject_le _ (Or.inr rfl)) n) _)

theorem complete (key : Input) :
    law (⋂ n, shortage key n) = 0 := by
  have small : (2 : ENNReal) * (1/16) < 1 := by
    rw [← mul_div_assoc,mul_one,ENNReal.div_lt_iff (by norm_num) (by simp)]
    norm_num
  have lim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one small
  have scaled := ENNReal.Tendsto.const_mul lim (Or.inr (by simp : (2 : ENNReal)^4 ≠ ⊤))
  rw [mul_zero] at scaled
  apply le_antisymm _ bot_le
  exact ge_of_tendsto scaled (Eventually.of_forall fun n =>
    (measure_mono (Set.iInter_subset _ n)).trans (bound key n))

def bad := ⋃ key : Input, ⋂ n, shortage key n

theorem null : law bad = 0 :=
  measure_iUnion_null (fun key => complete key)

theorem exists_sample {w : World} (ok : w ∉ bad) (pr : Digest) (tag pre : Input) :
    ∃ z, sampled pr tag pre (shared w) z := by
  let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  let key := (beginField parent tag goldilocksModulus 4).run.1.pending.input
  have good : ∃ n, w ∉ shortage key n := by
    by_contra! h
    exact ok (Set.mem_iUnion.mpr ⟨key,Set.mem_iInter.mpr h⟩)
  obtain ⟨n,hn⟩ := good
  cases eq : (OracleProgram.run (NativeFieldVector.request goldilocksModulus (n+4)
      parent tag 4) (shared w)).run.1 with
  | finished st tr =>
    exact ⟨TypedFieldRequest.scalarValue basis st.values,n+4,st,tr,eq,rfl⟩
  | suspended st =>
    exact (hn ((request_suspended_iff goldilocksModulus (n+4) parent tag 4 (shared w)).mp ⟨st,eq⟩)).elim

variable {r : ℕ} (pr : Digest) (key : Input) (plan : Fin r → Request) (w : World)

def view : View r := fun i =>
  if stop pr (plan i) ≤ key.length then
    let hit := sampled pr (plan i).tag (key.take (plan i).pos) (shared w)
    if h : ∃ z, hit z then h.choose else 0
  else 0

theorem ready (ok : w ∉ bad) : Ready pr key plan w (view pr key plan w) := by
  intro i
  have hit := exists_sample ok pr (plan i).tag (key.take (plan i).pos)
  unfold view
  split
  · simp only [dite_eq_left hit]
    exact hit.choose_spec
  · rfl

theorem prefix_view {pre : Input} (sub : pre <+: key) (ok : w ∉ bad) :
    WhirPriorScalars.back pr plan pre.length (view pr key plan w) = view pr pre plan w :=
  WhirBlockAccess.clip (ready pr key plan w ok) sub (ready pr pre plan w ok)
end
end FormalProof4FHE.HasteBoots.WhirTotalView
