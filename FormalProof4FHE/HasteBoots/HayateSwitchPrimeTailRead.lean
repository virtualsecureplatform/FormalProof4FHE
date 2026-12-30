module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailCast

@[expose] public section
/-! Read one pair of registers and the corresponding twiddles,
using each release loop's own iterator, permutation and byte cast. -/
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

theorem select (hi : i < q.n/8) : Step (head q last i) 2 (selected q last i) := by
  intro b
  let m := (head q last i).before vm body b 0
  have e : vm.run body ((head q last i).start b) 1 =
      Code.resume (124+offset last) (pc last 48 96)
        (if i < q.n/8 then some (.present (item q last i),m.write (123+offset last)
          (it q last (i+1))) else some (.absent,m)) := by cases last <;> rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,e,ite_eq_left hi]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem permute : Step (selected q last i) 1 (load q last i) := by
  intro b
  let m := (selected q last i).before vm body b 0
  cases last
  · change (load q false i).has (Code.resume 130 58
      ((Gather.permute2 (q.w (atW q false i)).val
        (q.w (atW q false i+1)).val).map (·,m)))
    rw [Gather.permute2_eq,cast_four]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · let v := bits (chunk q.w (atW q true i))
    change (load q true i).has (Code.resume 190 106
      ((Gather.permute1 (four (v 0) (v 1) (v 2) (v 3))).map (·,m)))
    rw [eta4 v,Gather.permute1_eq,cast_swap]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (h : Valid q last) (hi : i < q.n/8) :
    Step (load q last i) 1 (pair q last i) := by
  intro b
  let m := (load q last i).before vm body b 0
  have e : vm.run body ((load q last i).start b) 1 =
      Code.resume (137+offset last) (pc last 64 110)
        (some ((buffer q i).select [at8 q i/8],m)) := by cases last <;> rfl
  rw [e,load8 q last i h hi]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem separate : Step (pair q last i) 1 (split q last i) := by
  intro b
  let m := (pair q last i).before vm body b 0
  have e : vm.run body ((pair q last i).start b) 1 =
      Code.resume (135+offset last) (pc last 70 114)
        ((Gather.shuffle (if last then Code.interleave1 else Code.interleave2)
          (bits (first q i)) (bits (second q i))).map (·,m)) := by cases last <;> rfl
  rw [e,permute_pair]
  cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
