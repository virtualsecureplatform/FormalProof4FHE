module
public import FormalProof4FHE.HasteBoots.WhirHonestLiveRisk

@[expose] public section
/-! Exact probability of completed runs outside a chosen family or beyond the replay budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLiveTrace
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup monitor monitored)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value result)
open WhirHonestOuterRun (core)
open WhirHonestLiveCheck (live check exactCheck)
open WhirLogSelection (Trace record chosen seen fixed)
open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {Y : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (p : Program (Selection br ks index n m k))
    (probe : Program Y) (keep : Y → Finset (Selection br ks index n m k))

def observe := OracleProgram.bind (monitor probe (fun l y => (y,l.length))) fun e =>
  OracleProgram.bind p fun u =>
    monitor (core pow18 pr ctx b u) fun l v =>
      (e.1,e.2 + l.length,if l.length ≤ b then v.map (fun _ => u) else none)

theorem observed (w : World) :
    answer (observe pow18 pr ctx b p probe) w =
      (answer probe w,cost probe w + cost (core pow18 pr ctx b (answer p w)) w,
        answer (check pow18 pr ctx b p) w) := by
  change value (observe pow18 pr ctx b p probe) w = (_,_,value (check pow18 pr ctx b p) w)
  rw [observe,result,result,check,result]
  unfold value
  simp only [monitored]
  rfl

def residual : Set World :=
  {w | w ∈ live pow18 pr ctx b p ∧
    ¬ (cost probe w + cost (core pow18 pr ctx b (answer p w)) w ≤ q ∧
      answer p w ∈ keep (answer probe w))}

def omitted (t : Y × ℕ × Option (Selection br ks index n m k)) :=
  ∃ u, t.2.2 = some u ∧ ¬ (t.2.1 ≤ q ∧ u ∈ keep t.1)

theorem classified (w : World) :
    w ∈ residual pow18 pr ctx q b p probe keep ↔
      omitted q keep (answer (observe pow18 pr ctx b p probe) w) := by
  rw [observed]
  constructor
  · rintro ⟨ok,no⟩
    exact ⟨answer p w,(exactCheck pow18 pr ctx b p w _).mpr ⟨ok,rfl⟩,no⟩
  · rintro ⟨u,eq,no⟩
    obtain ⟨ok,rfl⟩ := (exactCheck pow18 pr ctx b p w u).mp eq
    exact ⟨ok,no⟩

def traces :=
  let o := observe pow18 pr ctx b p probe
  (logs (record o)).filter (fun l => omitted q keep (chosen o l))

def weight (t : Finset Trace) := ∑ l ∈ t, (256 : ENNReal)⁻¹ ^ (seen l).card

theorem mass :
    law (residual pow18 pr ctx q b p probe keep) =
      weight (traces pow18 pr ctx q b p probe keep) := by
  let o := observe pow18 pr ctx b p probe
  let s := residual pow18 pr ctx q b p probe keep
  rw [WhirAdaptiveSearch.partition o,weight]
  unfold traces
  dsimp only
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l hl
  have eq : cell l ∩ s = if omitted q keep (chosen o l) then cell l else ∅ := by
    ext w
    by_cases hw : w ∈ cell l
    · have same : answer o w = chosen o l := fixed o l hl w hw
      have iff : w ∈ s ↔ omitted q keep (chosen o l) :=
        (classified pow18 pr ctx q b p probe keep w).trans (by rw [← same])
      rw [Set.mem_inter_iff,iff]
      split <;> simp_all
    · split <;> simp [hw]
  change law (cell l ∩ s) = if omitted q keep (chosen o l) then _ else _
  rw [eq]
  split
  · exact assignment_mass _ _
  · exact measure_empty

end
end FormalProof4FHE.HasteBoots.WhirHonestLiveTrace
