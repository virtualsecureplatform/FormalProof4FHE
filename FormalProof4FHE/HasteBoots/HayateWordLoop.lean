module
public import FormalProof4FHE.HasteBoots.HayateStreamField

@[expose] public section
/-!
# Fixed-width candidate guard and receipt for the whole vector

The word loop uses the 128-bit candidate, comparison and mask
operations of the native word model. The argument covers all
coefficients, sharing the byte cursor between them. On completion
inside the core table, the 128-bit receipt counter cannot wrap.
-/
namespace FormalProof4FHE.HasteBoots.HayateWordLoop

open InputIndexedOracle (World Input)
open NativeTranscript (Transcript Observation)
open NativeFieldVector (State execute initial advance)
open CanonicalTranscriptSampler (executeRustWordPrefix rustWordValue executePrefix rustFieldReceipt)
open HayateCollector (prime)
open HayateFieldRequest (phase address tape out)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

theorem fits : prime < 2^128 := by decide +kernel

variable (w : World)

def word (r : State) :=
  let t := executeRustWordPrefix prime fits 1 r.phase w
  let value := rustWordValue prime fits t.1
  let z := match value with
    | none => {r with phase := t.1.phase, chunks := r.chunks ++ t.1.chunks}
    | some b => ⟨t.1.phase,r.remaining-1,r.values ++ [b.toNat],r.chunks ++ t.1.chunks⟩
  (z,t.2)

def loop : ℕ → State → State × List Observation
  | 0,r => (r,[])
  | f+1,r => if r.remaining = 0 then (r,[]) else
    let t := word w r
    let tail := loop f t.1
    (tail.1,t.2 ++ tail.2)

theorem single (r : State) :
    let t := executePrefix prime 1 r.phase w
    word w r = (advance prime r t.1,t.2) := by
  have h := CanonicalTranscriptSampler.rustWordPrefix_value_eq prime HayateTape.valid fits 1 r.phase w
  rw [CanonicalTranscriptSampler.executeRustWordPrefix_eq prime HayateTape.valid] at h
  unfold word
  rw [CanonicalTranscriptSampler.executeRustWordPrefix_eq prime HayateTape.valid]
  unfold CanonicalTranscriptSampler.value at h
  dsimp only
  cases hv : rustWordValue prime fits (executePrefix prime 1 r.phase w).1 <;>
    cases ha : (executePrefix prime 1 r.phase w).1.accepted <;>
    simp only [hv,ha,Option.map_none,Option.map_some,Option.some.injEq] at h
  · simp only [advance,ha]
  · contradiction
  · contradiction
  · simp only [advance,ha,h]

theorem exact (f : ℕ) (r : State) : loop w f r = execute prime f r w := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih => simp only [loop,execute,single,ih]

variable (s : Transcript) (a : Input) (n : ℕ)

theorem vector (r : State) :
    HayateStreamField.read w s a n = some r ↔
    ∃ f, (loop w f (initial (phase s a n) n)).1 = r ∧ r.remaining = 0 := by
  simp only [HayateStreamField.read,HayateStreamField.result,HayateStreamField.sourced,exact]

theorem retained :
    (out w s a n).phase.consumed = (out w s a n).chunks.flatten := by
  rw [HayateFieldRequest.collected]
  have h := NativeFieldVector.retains prime 576 [] (initial (phase s a n) n) w rfl
  simpa only [NativeFieldVector.Retains,List.nil_append] using h

theorem receipt :
    rustFieldReceipt w [] (out w s a n).chunks =
      NativeTranscript.receipt w (out w s a n).phase.consumed := by
  rw [retained,CanonicalTranscriptSampler.rustFieldReceipt_eq]
  · rfl
  rw [← retained,List.length_nil,Nat.zero_add]
  exact (HayateFieldRequest.consumed w s a n).2.2

theorem canonical {r : State}
    (ok : HayateStreamField.read w s a n = some r) (i : ℕ) (hi : i < r.values.length) :
    r.values[i] < prime ∧ (BitVec.ofNat 64 r.values[i]).toNat = r.values[i] := by
  obtain ⟨f,e,_⟩ := (vector w s a n r).mp ok
  rw [exact] at e
  have h := NativeFieldVector.values_valid prime f (initial (phase s a n) n) w
    (by simp [NativeFieldVector.ValuesValid,initial])
  rw [e] at h
  have lower := h _ (List.getElem_mem hi)
  exact ⟨lower,by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (lt_trans lower (by decide +kernel : prime < 2^64))]⟩

end
end FormalProof4FHE.HasteBoots.HayateWordLoop
