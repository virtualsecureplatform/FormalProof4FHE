module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut
import all Init.Data.String.Defs
@[expose] public section

/-! Recover native linear draws by their original absolute entry ordinal.
Each reader retains the actual preceding compression state, request, completed
collector and pair, with an ordered prefix and containing-log witness.
Repeated equal entries are not identified by membership or deduplicated.
These are execution facts, not an independent uniformity assumption. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReaders
open NativeGoldNttRelationSampling (Draw Compression Result Checked sample step step_spec)
open NativeGoldLinearSampling (Trace request)
open NativeTranscript (Transcript Observation utf8)
open NativeTranscriptExtension (Extends)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Reader (width : Usize) (fuel : ℕ) (world : World) (base : Transcript)
    (after : Compression) (log : List Observation) (ordinal : ℕ) where
  entry : Draw × NativeGoldCoefficientsQuery.Pair
  atEntry : after.entries[ordinal]? = some entry
  prior : Compression
  priorEntries : prior.entries = after.entries.take ordinal
  priorCount : prior.entries.length = ordinal
  parent : Extends base prior.parent
  requested : entry.1.request = request width prior.parent
  checked : Checked fuel world entry
  observed : (run (sample fuel entry.1.request) world).run.2.Sublist log

theorem Reader.mono {width : Usize} {fuel : ℕ} {world : World} {base : Transcript}
    {after : Compression} {before later : List Observation} {ordinal : ℕ}
    (reader : Reader width fuel world base after before ordinal) (included : before.Sublist later) :
    Nonempty (Reader width fuel world base after later ordinal) :=
  ⟨⟨reader.entry,reader.atEntry,reader.prior,reader.priorEntries,reader.priorCount,
    reader.parent,reader.requested,reader.checked,reader.observed.trans included⟩⟩

theorem entries_prefix {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∃ suffix, after.entries = before.entries ++ suffix := by
  induction trace with
  | done progress => cases done; exact ⟨[],by simp⟩
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    obtain ⟨suffix,appended⟩ := ih done
    refine ⟨(⟨⟨request width progress.parent,state,parent⟩,pair⟩ :: suffix),?_⟩
    rw [appended,same]
    simp only [List.append_assoc,List.singleton_append]

theorem readers {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ ordinal, before.entries.length ≤ ordinal → ordinal < after.entries.length →
      Nonempty (Reader width fuel world before.parent after log ordinal) := by
  induction trace with
  | done progress =>
    cases done
    intro ordinal lower upper
    omega
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    have extended := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel progress.parent .vector
      (utf8 "packed linear independent challenges") width world (by decide +kernel) state parent collected
    have first : Extends progress.parent next.parent := by rw [same]; exact extended
    intro ordinal lower upper
    by_cases atHead : ordinal = progress.entries.length
    · subst ordinal
      obtain ⟨suffix,appended⟩ := entries_prefix tail after done
      have finalEntries : after.entries = progress.entries ++
          (⟨request width progress.parent,state,parent⟩,pair)::suffix := by
        rw [appended,same]
        simp only [List.append_assoc,List.singleton_append]
      refine ⟨⟨(⟨request width progress.parent,state,parent⟩,pair),?_,progress,?_,rfl,
        Extends.refl _,rfl,⟨collected,paired⟩,?_⟩⟩
      · rw [finalEntries]
        simp
      · rw [finalEntries]
        simp
      · change (run (sample fuel (request width progress.parent)) world).run.2.Sublist (log++later)
        rw [executed]
        exact List.sublist_append_left _ _
    · have nextCount : next.entries.length = progress.entries.length+1 := by
        rw [same,List.length_append,List.length_singleton]
      obtain ⟨reader⟩ := ih done ordinal (by omega) upper
      exact ⟨⟨reader.entry,reader.atEntry,reader.prior,reader.priorEntries,reader.priorCount,
        first.trans reader.parent,reader.requested,reader.checked,
        reader.observed.trans (List.sublist_append_right _ _)⟩⟩

theorem compress (width : Usize) (fuel count : ℕ) (before : Compression) (world : World) (after : Compression)
    (executed : (run (NativeGoldLinearSampling.compress width fuel count before) world).run.1 = .done after)
    (index : Fin count) :
    Nonempty (Reader width fuel world before.parent after
      (run (NativeGoldLinearSampling.compress width fuel count before) world).run.2
      (before.entries.length+index.val)) := by
  have trace := NativeGoldLinearSampling.compress_trace width fuel count before world
  have length := (trace.completed after executed).1
  exact readers trace after executed _ (by omega) (by omega)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReaders
