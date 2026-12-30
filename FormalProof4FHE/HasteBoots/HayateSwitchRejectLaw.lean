module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofFields

@[expose] public section
/-! Unbounded sequential rejection sampling from independent bytes.
Track the retained prefix at each finite fuel and take an increasing
union. This gives exact uniformity for every finite requested length. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Sampling
open InputIndexedOracle (World law shake)
open MeasureTheory
open NativeFields (Goldilocks goldilocksModulus)
open HayateTape (Word)
open OracleComp
open scoped ENNReal
variable (x : Bytes)


def word (w : World) (i : ℕ) : Word := fun b => shake w x (8*i+b.val)

def batch (f : ℕ) (w : World) : Option (Fin n → Goldilocks) :=
  HayateTape.read n (InputIndexedOracle.block w x 0 (f*8))

def kept (f : ℕ) (w : World) := Stream.keep ((List.range f).map (word x w))

theorem decoded (f : ℕ) (w : World) (v : Fin n → Goldilocks) :
    batch x f w = some v ↔ List.ofFn v <+: kept x f w := by
  let g : Fin f → Word := NativeAtomicIndexLaw.blocks f (InputIndexedOracle.block w x 0 (f*8))
  have eq : List.ofFn g = (List.range f).map (word x w) := by
    apply Single.Xof.by_index
    intro j
    change NativeAtomicIndexLaw.blocks f (InputIndexedOracle.block w x 0 (f*8)) j =
      (word x w j.val : Fin 8 → Byte)
    funext b
    rw [NativeAtomicIndexLaw.blocks_apply]
    simp only [InputIndexedOracle.block,Nat.zero_add,word]
  exact (Stream.collected g v).trans (iff_of_eq (congrArg (fun l => List.ofFn v <+: Stream.keep l) eq))

theorem more {f g : ℕ} (le : f ≤ g) (w : World) : kept x f w <+: kept x g w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  apply List.IsPrefix.filterMap
  rw [List.range_add,List.map_append]
  exact List.prefix_append _ _

def outputs (w : World) (v : Fin n → Goldilocks) := ∃ f, batch x f w = some v

theorem unique {w : World} {v u : Fin n → Goldilocks}
    (a : outputs x w v) (b : outputs x w u) : v = u := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  have advance (r : Fin n → Goldilocks) {i : ℕ} (hi : batch x i w = some r)
      (le : i ≤ max f g) : batch x (max f g) w = some r :=
    (decoded x _ _ _).mpr (((decoded x _ _ _).mp hi).trans (more x le w))
  exact Option.some.inj ((advance _ hf (le_max_left _ _)).symm.trans
    (advance _ hg (le_max_right _ _)))

variable (event : (Fin n → Goldilocks) → Prop)

def reached (f : ℕ) := {w : World | ∃ v, batch x f w = some v ∧ event v}

theorem increasing : Monotone (reached x event) := by
  rintro f g le w ⟨v,hv,h⟩
  exact ⟨v,(decoded x _ _ _).mpr (((decoded x _ _ _).mp hv).trans (more x le w)),h⟩

theorem finite_law (f : ℕ) :
    law (reached x event f) = BudgetedUniformSequence.completion HayateTape.step f n *
      Pr{let v ← $ᵗ (Fin n → Goldilocks)}[event v] := by
  have eq : reached x event f =
      {w | (batch x f w).elim False event} := by
    ext w
    simp only [reached,Set.mem_ofPred_eq]
    cases batch (n := n) x f w <;> simp
  rw [eq]
  exact (WhirGroundLaw.raw f x (fun v => (HayateTape.read n v).elim False event)).trans
    (HayateTape.raw_law f n event)

theorem union_eq :
    {w | ∃ v, outputs x w v ∧ event v} = ⋃ f, reached x event f := by
  ext w
  simp only [Set.mem_iUnion,reached,Set.mem_ofPred_eq,outputs]
  grind

theorem uniform :
    law {w | ∃ v, outputs x w v ∧ event v} = Pr{let v ← $ᵗ (Fin n → Goldilocks)}[event v] := by
  rw [union_eq,(increasing x event).measure_iUnion]
  simp only [finite_law,← ENNReal.iSup_mul,HayateTape.step,
    HayateGoldSix.shared_completion _ HayateTape.valid,one_mul]

end Sampling

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
