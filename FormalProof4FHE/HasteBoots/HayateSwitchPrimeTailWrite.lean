module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailCast

@[expose] public section
/-! Check multiply, add, subtract, the second interleave
and the actual indirect store, through the back edge of both loops. -/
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

namespace Tail
variable (q : Pass) (last : Bool) (i : ℕ)

theorem do_times : Step (split q last i) 1 (multiplied q last i) := by
  intro bank
  let m := (split q last i).before vm body bank 0
  have e : vm.run body ((split q last i).start bank) 1 =
      Code.resume (139+offset last) (pc last 76 118)
        ((operations 857 [unit,token,packed (y q last i),packed (w q last i)]).map (·,m)) :=
    by cases last <;> rfl
  rw [e,packed_times]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem do_plus : Step (multiplied q last i) 1 (added q last i) := by
  intro bank
  let m := (multiplied q last i).before vm body bank 0
  have e : vm.run body ((multiplied q last i).start bank) 1 =
      Code.resume (147+offset last) (pc last 82 122)
        ((operations 858 [unit,token,packed (x q last i),packed (prod q last i)]).map (·,m)) :=
    by cases last <;> rfl
  rw [e,packed_plus]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem do_minus : Step (added q last i) 1 (combined q last i) := by
  intro bank
  let m := (added q last i).before vm body bank 0
  have e : vm.run body ((added q last i).start bank) 1 =
      Code.resume (152+offset last) (pc last 87 126)
        ((operations 859 [unit,token,packed (x q last i),packed (prod q last i)]).map (·,m)) :=
    by cases last <;> rfl
  rw [e,packed_minus]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem reassemble : Step (combined q last i) 1 (issue q last i) := by
  intro bank
  let m := (combined q last i).before vm body bank 0
  have e : vm.run body ((combined q last i).start bank) 1 =
      Code.resume (160+offset last) (pc last 92 128)
        ((Gather.shuffle (if last then Code.interleave1 else Code.interleave2)
          (bits (plus q last i)) (bits (minus q last i))).map (·,m)) := by cases last <;> rfl
  rw [e,permute_pair]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cast_out (h : Valid q last) (hi : i < q.n/8) :
    Step (issue q last i) 1 (write q last i) := by
  intro bank
  let m := (issue q last i).before vm body bank 0
  have e : vm.run body ((issue q last i).start bank) 1 =
      Code.resume (159+offset last) (pc last 98 130)
        (some (output q last i,m)) := by cases last <;> rfl
  rw [e,output_eq q last i h hi]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem publish (h : Valid q last) (hi : i < q.n/8) :
    Step (write q last i) 1 (head q last (i+1)) := by
  intro bank
  cases last <;> exact ⟨rfl,rfl,rfl,save8 q _ i h hi,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
