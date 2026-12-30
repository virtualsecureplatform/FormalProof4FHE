module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeWork

@[expose] public section
/-! The scalar loop loads the low word twice. The SIMD loop
casts both registers before entering the multiplication. Derive both
operand orders from their respective source blocks. -/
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

def launch := if l.width = 1 then l.selected q j i else
  l.stage q j i (l.loc 0 0 104 59)
    (l.pointers q j i ++ [(l.loc 0 0 76 81,l.a q j i),(l.loc 0 0 78 83,l.b q j i)])

def old (k : ℕ) := if l.width = 1 then
    (l.mem q.cap (l.current q j i)).select (l.indices k) else l.read q.x k

theorem old_left (h : l.Bounds q j i) : l.old q j i (l.low q j i) = l.a q j i := by
  rw [old,l.read_low q j i h]
  split <;> rfl

theorem old_right (h : l.Bounds q j i) : l.old q j i (l.high q j i) = l.b q j i := by
  rw [old,l.read_high q j i h]
  split <;> rfl

theorem load (h : l.Bounds q j i) :
    l.Step (l.selected q j i) (l.loc 0 0 2 2) (l.launch q j i) := by
  intro bank
  have a := l.read_low q j i h
  have b := l.read_high q j i h
  cases l
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,a,b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,a,b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem multiply (h : l.Bounds q j i) :
    l.Step (l.launch q j i) 1 (l.multiplied q j i) := by
  intro bank
  let m := (l.launch q j i).before l.vm l.body bank 0
  have e : l.vm.run l.body ((l.launch q j i).start bank) 1 =
      Code.resume (l.loc 61 67 80 85) (l.loc 42 49 108 61)
        ((l.opcode 711 857 (l.old q j i (l.high q j i)) (l.scalarOrSplat (q.factor j))).map
          (·,m)) := by cases l <;> rfl
  rw [e,l.old_right q j i h,l.product]
  cases l
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
