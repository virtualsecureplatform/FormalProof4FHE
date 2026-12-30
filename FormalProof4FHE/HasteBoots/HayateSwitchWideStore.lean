module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideBuffer
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeMac
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! The two stores of one accumulator pair. Repack the four arrays
between consecutive diagonals so that each source load sees exactly
the updated prefix of the appropriate array. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace MultiplyAccumulate
open Source.Code (Entry Path)

def put (v : V) (j i : ℕ) (x : Acc) :=
  (v.replace [j,i] (.wide x.1)).replace [j+1,i] (.word x.2)

def patch {n : ℕ} (l r : Fin n → Acc) (i : ℕ) : Fin n → Acc :=
  fun k => if k.val < i then r k else l k

def part (s t : Buffer) (u w : ℕ) : Buffer :=
  ⟨patch s.u t.u u,patch s.w t.w w⟩

theorem adjust {n : ℕ} (l r : Fin n → Acc) (i : Fin n) (f : Acc → V) :
    (array (f ∘ patch l r i.val)).replace [i.val] (f (r i)) =
    array (f ∘ patch l r (i.val+1)) := by
  simp only [array,Cell.replace,ite_eq_left i.isLt]
  congr 1
  funext j
  by_cases e : j = i.val
  · subst j
    simp [i.isLt,patch]
  · have eq : j < i.val+1 ↔ j < i.val := by omega
    simp [e,patch,eq]

theorem storeU (s t : Buffer) (w : ℕ) (i : Fin 6) :
    put (pack (part s t i.val w)) 0 i.val (t.u i) = pack (part s t (i.val+1) w) := by
  have lo := adjust s.u t.u i (fun x => .wide x.1)
  have hi := adjust s.u t.u i (fun x => .word x.2)
  unfold put pack
  rw [Cell.replace,Cell.replace]
  congr 1
  funext k
  match k with
  | 0 => exact lo
  | 1 => exact hi
  | 2 | 3 | _+4 => rfl

theorem storeW (s t : Buffer) (u : ℕ) (i : Fin 5) :
    put (pack (part s t u i.val)) 2 i.val (t.w i) = pack (part s t u (i.val+1)) := by
  have lo := adjust s.w t.w i (fun x => .wide x.1)
  have hi := adjust s.w t.w i (fun x => .word x.2)
  unfold put pack
  rw [Cell.replace,Cell.replace]
  congr 1
  funext k
  match k with
  | 2 => exact lo
  | 3 => exact hi
  | 0 | 1 | _+4 => rfl

theorem done (s t : Buffer) : part s t 6 5 = t := by
  change Buffer.mk _ _ = Buffer.mk t.u t.w
  congr 1 <;> funext i <;> exact ite_eq_left i.isLt

end MultiplyAccumulate

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
