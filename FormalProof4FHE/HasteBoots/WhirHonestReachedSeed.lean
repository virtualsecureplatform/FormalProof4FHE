module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceLaw
public import FormalProof4FHE.HasteBoots.WhirLookupRegistration

@[expose] public section
/-! Charge a seed at the first exposure of any nonce in its cycle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedSeed
open InputIndexedOracle NativeTranscript OracleMachine MeasureTheory
open WhirJointQueries (Log Seed powInput)
open WhirSharedMachine (exposed history first shared zero_log just_exposed)
open WhirMerkleCache (keys mem_keys)
open WhirGroundQueries (answer follow nonce unchanged)
open WhirPowRetries (cycle pending miss)
open WhirLogSelection (seen)
open WhirLifetimeSearch (path)
open WhirLookupRegistration (monitor monitored)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → Command S A) (start : S)

def New (h : Log (S ⊕ A)) (s : Seed) :=
  s.1.length = 32 ∧ (∃ n, first step h = some (powInput s n)) ∧
    ∀ n, powInput s n ∉ keys h.2

private theorem unique {h : Log (S ⊕ A)} {s t : Seed}
    (a : New step h s) (b : New step h t) : cycle s = cycle t := by
  obtain ⟨_,hs⟩ := a.2.1
  obtain ⟨_,ht⟩ := b.2.1
  have eq := Option.some.inj (hs.symm.trans ht)
  unfold powInput at eq
  have same : s.1 = t.1 := List.append_cancel_left
    (List.append_inj eq (by simp only [List.length_append,a.1,b.1])).1
  funext i
  simp only [cycle,powInput,same]

theorem earliest (w : World) (s : Seed) (len : s.1.length = 32) (q : ℕ)
    (hit : ∃ n, powInput s n ∈ keys (history step q start w).2) :
    ∃ i : Fin q, New step (history step i start w) s := by
  induction q with
  | zero => simp [history,zero_log,keys] at hit
  | succ q ih =>
    by_cases prev : ∃ n, powInput s n ∈ keys (history step q start w).2
    · obtain ⟨i,hi⟩ := ih prev
      exact ⟨i.castSucc,hi⟩
    obtain ⟨n,hn⟩ := hit
    have before : (history step q start w).2.any (exposed (powInput s n)) = false := by
      exact Bool.eq_false_iff.mpr (fun e => prev ⟨n,(mem_keys _ _).mpr e⟩)
    refine ⟨⟨q,by omega⟩,len,⟨n,just_exposed step (history step q start w) _ w before ?_⟩,
      fun m hm => prev ⟨m,hm⟩⟩
    rw [mem_keys] at hn
    unfold history at hn before
    rw [take_resume,OracleProgram.run_bind,ObservationReplay.run_bind] at hn
    unfold history
    simpa only [List.any_append,before,Bool.false_or] using hn

variable (b q : ℕ)

private theorem fresh (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (l : List Observation) (a : Seed) (w : World)
    (unused : ∀ n, powInput a n ∉ keys l) :
    MeasurableSet (pending b (cycle a) q) ∧
      law (OraclePosterior.override (seen l) w ⁻¹' pending b (cycle a) q) = miss b ^ q := by
  let next := fun s => pending b (cycle s) q
  have same (v : World) (i : ℕ) :
      sha512 (shared (OraclePosterior.override (seen l) w v)) (cycle a i) =
        sha512 (shared v) (cycle a i) := by
    rw [WhirSharedMachine.digest,WhirSharedMachine.digest]
    refine unchanged l (cycle a i) ?_ w v 64
    exact unused (nonce i)
  have restore : OraclePosterior.override (seen l) w ⁻¹' next a = next a := by
    ext v
    simp only [next,WhirPowRetries.pending_eq,WhirSearchSurvival.avoid,Set.mem_preimage,
      Set.mem_iInter,Set.mem_compl_iff,WhirAdaptiveInputs.pow_hit]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    rw [same]
  change MeasurableSet (next a) ∧ law (OraclePosterior.override (seen l) w ⁻¹' next a) = _
  rw [restore]
  exact ⟨by rw [show next a = _ from WhirPowRetries.pending_eq b (cycle a) q]
            exact WhirSearchSurvival.avoid_measurable _ _,
    WhirPowRetries.before_wrap b grind a q fit⟩

def touched (i : ℕ) : Set World := {w | ∃ s, New step (history step i start w) s ∧
  w ∈ pending b (cycle s) q}

theorem charge (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) (i : ℕ) :
    law (touched step start b q i) ≤ miss b ^ q := by
  let p := monitor (take step i start) (fun l x => (x,l))
  have out (w) : answer p w = history step i start w := by
    simp only [answer,p,monitored,history]
    rfl
  have log (w) : path p w = (history step i start w).2 := by
    simp only [path,p,monitored,history]
  let keep := fun h => ∃ s, New step h s
  let pick := fun h => if e : keep h then Classical.choose e else (([],⟨[],fun _ => 0⟩) : Seed)
  have ok (h) (e : keep h) : New step h (pick h) := by
    simp only [pick,dite_eq_left e]
    exact Classical.choose_spec e
  let next := fun h => pending b (cycle (pick h)) q
  have eq := follow p keep next (miss b ^ q) (by
    intro w e
    rw [log,← out]
    exact fresh b q grind fit _ _ w (ok _ e).2.2)
  refine (measure_mono ?_).trans (eq.le.trans ?_)
  · rintro w ⟨s,hs,hp⟩
    rw [Set.mem_ofPred_eq,out]
    have e : keep (history step i start w) := ⟨s,hs⟩
    exact ⟨e,by unfold next; rwa [unique step (ok _ e) hs]⟩
  · exact mul_le_of_le_one_left' (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)

def Good (w : World) (l : List Observation) :=
  ∀ s : Seed, s.1.length = 32 → ∀ n, powInput s n ∈ keys l → w ∉ pending b (cycle s) q

theorem search (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) (limit : ℕ) :
    law {w | ¬ Good b q w (history step limit start w).2} ≤
      (limit : ENNReal) * miss b ^ q := by
  let events := fun i : Fin limit => touched step start b q i
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · intro w bad
    by_contra absent
    apply bad
    intro s len n hit hp
    obtain ⟨i,hi⟩ := earliest step start w s len limit ⟨n,hit⟩
    exact absent (Set.mem_iUnion.mpr ⟨i,s,hi,hp⟩)
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin limit => fun _ => charge step start b q grind fit i)

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedSeed
