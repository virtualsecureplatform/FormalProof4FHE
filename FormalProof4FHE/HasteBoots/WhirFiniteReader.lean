module
public import FormalProof4FHE.HasteBoots.WhirPacketMass

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFiniteReader
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirMultiProof (Cache)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output)
open WhirForkExecution (Check)
open WhirContinuation (Trace)
open WhirRepresentative (Geometry empty program final Reached step first second third)
open WhirReaderRisk (Readers Initial Points packet late miss risk)
open WhirDecodedReader (Extension)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {g n m k : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

open WhirPacketMass (weight logs present restore)
open WhirPreludeCases (tape)
open WhirPrefixRisk (Slot pair score localRisk failure reaches)

def pool := logs (step k) (program pr pub q fuel init (empty z)) q

def cost (x : Slot) (c : Cache) :=
  ∑ l ∈ (pool z pr pub q fuel init).filter
    (fun l => tape l ∈ failure z pr pub q fuel init x c), weight l

theorem cost_eq (x : Slot) (c : Cache) :
    cost z pr pub q fuel init x c = law (failure z pr pub q fuel init x c) := by
  symm
  apply WhirPacketMass.mass
  rintro u v eq ⟨a,p,o,tr,hit,key,no⟩
  obtain ⟨done,same⟩ := WhirReaderRisk.replay z pr pub q fuel init eq hit
  exact ⟨a,p,o,tr,done,key,fun yes => no (same.symm ▸ yes)⟩

/-- A reader can use any realized cache, even from another prefix. -/
def least (x : Slot) :=
  (pool z pr pub q fuel init).inf fun l =>
    cost z pr pub q fuel init x (final z pr pub q fuel init (tape l))

theorem lower (x : Slot) :
    localRisk z pr pub q fuel init x ≤ least z pr pub q fuel init x := by
  unfold least
  refine Finset.le_inf fun l _ => ?_
  rw [cost_eq]
  exact iInf_le (fun c => law (failure z pr pub q fuel init x c)) _

theorem best (x : Slot) (w : World) :
    least z pr pub q fuel init x ≤ score z pr pub q fuel init x w := by
  let p := program pr pub q fuel init (empty z)
  let l := WhirPacketMass.logOf (step k) p q w
  have mem : l ∈ pool z pr pub q fuel init := present _ _ _ _
  have same : final z pr pub q fuel init (tape l) = final z pr pub q fuel init w :=
    (WhirMerkleCache.stable (step k) p (le_refl q) w (tape l) (restore _ _ _ w)).2
  unfold least
  refine (Finset.inf_le mem).trans ?_
  rw [cost_eq,same]
  exact le_rfl

theorem comparison (x : Slot) :
    least z pr pub q fuel init x ≤ pair z pr pub q fuel init x := by
  let s := reaches z pr pub q fuel init x
  by_cases zero : law s = 0
  · refine (best z pr pub q fuel init x (fun _ => 0)).trans ?_
    have sub (c : Cache) : failure z pr pub q fuel init x c ⊆ s := by
      rintro w ⟨a,p,o,tr,ok,key,_⟩
      exact ⟨a,p,o,tr,ok,key⟩
    exact (measure_mono (sub _)).trans (zero.le.trans bot_le)
  unfold pair
  dsimp only
  rw [ENNReal.le_div_iff_mul_le (Or.inl zero) (Or.inl (measure_ne_top law s))]
  have le : (∫⁻ _ : World in s, least z pr pub q fuel init x ∂law) ≤
      ∫⁻ v in s, score z pr pub q fuel init x v ∂law :=
    lintegral_mono (best z pr pub q fuel init x)
  simpa only [lintegral_const,Measure.restrict_apply_univ] using le

def used (w : World) : Finset Slot :=
  match (packet z pr pub q fuel init w).1 with
  | .inr (some (a,p,o)) =>
    match (OracleProgram.run (WhirRepresentative.run pr pub q fuel (empty z) a p o)
        (WhirSharedMachine.shared w)).run.1 with
    | some tr => Finset.univ.image fun j => (j,WhirPrefixRisk.keys p o tr j)
    | none => ∅
  | _ => ∅

def slots := (pool z pr pub q fuel init).biUnion fun l =>
  used z pr pub q fuel init (tape l)

theorem included (x : Slot) (w : World)
    (h : w ∈ reaches z pr pub q fuel init x) : x ∈ slots z pr pub q fuel init := by
  let prog := program pr pub q fuel init (empty z)
  let l := WhirPacketMass.logOf (step k) prog q w
  have mem : l ∈ pool z pr pub q fuel init := present _ _ _ _
  obtain ⟨a,p,o,tr,hit,key⟩ := h
  have ok : Reached z pr pub q fuel init (tape l) a p o tr :=
    (WhirReaderRisk.replay z pr pub q fuel init (restore _ _ _ w).symm hit).1
  have acc : (packet z pr pub q fuel init (tape l)).1 = .inr (some (a,p,o)) := ok.1
  refine Finset.mem_biUnion.mpr ⟨l,mem,?_⟩
  simp only [used,acc,ok.2]
  exact Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,Prod.ext rfl key⟩

def total := ∑ x ∈ slots z pr pub q fuel init, least z pr pub q fuel init x

theorem expansion : total z pr pub q fuel init = ∑' x, least z pr pub q fuel init x := by
  symm
  apply tsum_eq_sum
  intro x hx
  have no (c : Cache) : failure z pr pub q fuel init x c = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨a,p,o,tr,ok,key,_⟩
    exact hx (included z pr pub q fuel init x w ⟨a,p,o,tr,ok,key⟩)
  apply le_antisymm _ bot_le
  refine (best z pr pub q fuel init x (fun _ => 0)).trans ?_
  rw [score,no,measure_empty]
  exact le_rfl

theorem improves :
    total z pr pub q fuel init ≤ ∑' x, pair z pr pub q fuel init x := by
  rw [expansion]
  exact ENNReal.tsum_le_tsum (comparison z pr pub q fuel init)

theorem bound :
    risk z pr pub q fuel init ≤ law (late z pr pub q fuel init) + total z pr pub q fuel init := by
  rw [expansion]
  exact (WhirPrefixRisk.sum_bound z pr pub q fuel init).trans
    (add_le_add le_rfl (ENNReal.tsum_le_tsum (lower z pr pub q fuel init)))

theorem timing (hq : q ≤ 2^46) :
    risk z pr pub q fuel init ≤ 1 / 2^163 + total z pr pub q fuel init :=
  (bound z pr pub q fuel init).trans
    (add_le_add (WhirSeedTiming.full32 q z pr pub init fuel hq) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirFiniteReader
