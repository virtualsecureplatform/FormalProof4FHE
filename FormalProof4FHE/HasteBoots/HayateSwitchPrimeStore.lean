module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeLoad

@[expose] public section
/-! Follow both output calls and both stores. Read the second
operand before committing either result to the backing allocation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Loop
variable (l : Loop) (q : Pass) (j i : ℕ)

theorem plus (h : l.Valid q) (hj : j < q.m) (hi : i < l.count q) :
    l.Step (l.multiplied q j i) 1 (l.added q j i) := by
  intro bank
  let m := (l.multiplied q j i).before l.vm l.body bank 0
  have e : l.vm.run l.body ((l.multiplied q j i).start bank) 1 =
      Code.resume (l.loc 68 74 88 93) (l.loc 44 51 112 63)
        ((l.opcode 712 858 (l.old q j i (l.low q j i)) (l.t q j i)).map (·,m)) :=
    by cases l <;> rfl
  rw [e,l.old_left q j i (l.bounds q j i h hj hi),(l.pair_eq q j i h hj hi).1]
  cases l
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem minus (h : l.Valid q) (hj : j < q.m) (hi : i < l.count q) :
    l.Step (l.added q j i) 1 (l.combined q j i) := by
  intro bank
  let m := (l.added q j i).before l.vm l.body bank 0
  have e : l.vm.run l.body ((l.added q j i).start bank) 1 =
      Code.resume (l.loc 72 78 93 98) (l.loc 46 53 116 65)
        ((l.opcode 713 859 (l.old q j i (l.low q j i)) (l.t q j i)).map (·,m)) :=
    by cases l <;> rfl
  rw [e,l.old_left q j i (l.bounds q j i h hj hi),(l.pair_eq q j i h hj hi).2]
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem publish (h : l.Bounds q j i) :
    l.Step (l.combined q j i) (l.loc 1 1 3 3) (l.head q j (i+1)) := by
  intro bank
  have eq := (congrArg (fun data : V => data.replace (l.indices (l.high q j i)) (l.v q j i))
    (l.write_low q j i h)).trans (l.write_high q j i h)
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
