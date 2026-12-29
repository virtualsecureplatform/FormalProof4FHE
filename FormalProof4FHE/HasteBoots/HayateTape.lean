module
public import FormalProof4FHE.HasteBoots.HayateGoldSix
public import FormalProof4FHE.HasteBoots.HayateQuery
public import FormalProof4FHE.HasteBoots.NativeFieldVectorFresh

@[expose] public section
/-!
# Field challenges from finite uniform oracle responses

A response contains a fixed number of consecutive little-endian
64-bit candidates. The collector uses a single cursor, advancing after
every rejection. Its success law is exactly scaled uniform. Exhaustion
is an event on the same tape and can be charged to the adversary.
No bound on the number of retries is imposed on the Rust sampler.
-/
namespace FormalProof4FHE.HasteBoots.HayateTape

open OracleSpec OracleComp MeasureTheory NativeFields BudgetedUniformSequence
open WhirNoPowQueries HayateFiatShamir
open scoped Classical ENNReal
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

abbrev Word := CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount goldilocksModulus)
abbrev step := CanonicalCoefficientVector.scalar goldilocksModulus 1
abbrev chance := CanonicalCoefficientVector.completion goldilocksModulus 1
theorem valid : 1 < goldilocksModulus := by decide

def collect : (fuel count : ℕ) → (Fin fuel → Word) → Option (Fin count → Goldilocks)
  | _, 0, _ => some Fin.elim0
  | 0, _+1, _ => none
  | f+1, n+1, v =>
    match NativeFieldVectorFresh.candidate goldilocksModulus (v 0) with
    | none => collect f (n+1) (Fin.tail v)
    | some x => (collect f n (Fin.tail v)).map (Fin.cons x)

def read {f : ℕ} (n : ℕ) (raw : RawNoPow f) : Option (Fin n → Goldilocks) :=
  collect f n (NativeAtomicIndexLaw.blocks f raw)

theorem collector (f n : ℕ) (event : Option (Fin n → Goldilocks) → Prop) :
    Pr{let v ← $ᵗ (Fin f → Word)}[event (collect f n v)] =
      Pr{let out ← program step f n}[event out] := by
  induction f generalizing n with
  | zero =>
    cases n with
    | zero => by_cases yes : event (some Fin.elim0) <;> simp [collect, program, yes, prEvent_norm]
    | succ n => by_cases yes : event none <;> simp [collect, program, yes, prEvent_norm]
  | succ f ih =>
    cases n with
    | zero =>
      by_cases yes : event (some Fin.elim0) <;> simp [collect, program, yes, prEvent_norm]
      exact ENNReal.div_self (by positivity) (by finiteness)
    | succ n =>
      rw [← OptionalUniformSequence.uniform_cons (fun v => event (collect (f+1) (n+1) v)),
        program]
      have hs : step = NativeFieldVectorFresh.candidate goldilocksModulus <$> ($ᵗ Word) :=
        NativeFieldVectorFresh.scalar_eq _
      rw (occs := .pos [1]) [hs]
      rw [bind_map_left]
      trans Pr{let out ← (do
        let h ← $ᵗ Word
        let r ← $ᵗ (Fin f → Word)
        pure (collect (f+1) (n+1) (Fin.cons h r)))}[event out]
      · simp only [prEvent_norm]
      apply prEvent_bind_congr
      intro head
      rw [bind_pure_comp, prEvent_map]
      simp only [collect, Fin.cons_zero, Fin.tail_cons]
      cases NativeFieldVectorFresh.candidate goldilocksModulus head with
      | none => exact ih (n+1) event
      | some x =>
        rw [prEvent_map]
        exact ih n (fun rest => event (rest.map (Fin.cons x)))

theorem raw_law (f n : ℕ) (event : (Fin n → Goldilocks) → Prop) :
    Pr{let v ← $ᵗ (RawNoPow f)}[(read n v).elim False event] =
      completion step f n * Pr{let out ← $ᵗ (Fin n → Goldilocks)}[event out] := by
  refine (SampleableType.prEvent_uniformSample_equiv (NativeAtomicIndexLaw.blocks f)
    (fun v => (collect f n v).elim False event)).trans ?_
  exact (collector f n (fun r => r.elim False event)).trans
    (probability step chance (CanonicalCoefficientVector.scalar_law _ valid 1) f n event)

def fraction {Y : Type} [Fintype Y] (event : Y → Prop) : ℝ :=
  rate (fun _ : Unit => event) ()

theorem real_uniform {Y : Type} [SampleableType Y] [Fintype Y] (event : Y → Prop) :
    (Pr{let y ← $ᵗ Y}[event y]).toReal = fraction event := by
  rw [SampleableType.prEvent_uniformSample, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

theorem prime_law (f n : ℕ) (event : (Fin n → Goldilocks) → Prop) :
    fraction (fun v : RawNoPow f => (read n v).elim False event) =
      (completion step f n).toReal * fraction event := by
  rw [← real_uniform, raw_law, ENNReal.toReal_mul, real_uniform]

open HayateGoldSix (K basis)
local instance : SampleableType K := SampleableType.ofFintype _

def sextic {f : ℕ} (raw : RawNoPow f) : Option K :=
  (read (1*6) raw).map (fun v => CanonicalExtensionSampler.assemble basis v 0)

theorem sextic_law (f : ℕ) (event : K → Prop) :
    fraction (fun v : RawNoPow f => (sextic v).elim False event) =
      (completion step f 6).toReal * fraction event := by
  simp only [sextic, Option.elim_map]
  rw [prime_law]
  apply congrArg ((completion step f 6).toReal * ·)
  let e : (Fin 1 → K) ≃ K :=
    ⟨fun v => v 0, fun z _ => z, fun v => by funext i; rw [Subsingleton.elim i 0], fun _ => rfl⟩
  have eq := (CanonicalExtensionSampler.uniform_assembly basis 1 (fun v => event (v 0))).trans
    (SampleableType.prEvent_uniformSample_equiv e event)
  exact (real_uniform _).symm.trans ((congrArg ENNReal.toReal eq).trans (real_uniform _))

end
end FormalProof4FHE.HasteBoots.HayateTape
