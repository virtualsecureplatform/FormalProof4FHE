module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedGather
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedMac
public import FormalProof4FHE.HasteBoots.HayateGoldScalar

@[expose] public section
/-! The six fields of Ext6Acc192x8 have lengths 6,6,6,5,5,5.
The two sets of diagonals are kept separate during accumulation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
open HayateGoldSix.Lazy (IJ direct wrapped coeff prod convolution convolution_bound convolution_eq)

def zeros : Tris := (dup (word 0),dup (word 0),dup (word 0))

structure Buffer where
  u : Fin 6 → Tris
  w : Fin 5 → Tris

def empty : Buffer := ⟨fun _ => zeros,fun _ => zeros⟩

def Buffer.top (s : Buffer) (k : Fin 6) : Tris :=
  if h : k.val < 5 then s.w ⟨k.val,h⟩ else zeros

def terms (a b : Columns) (s : Tris) (xs : List IJ) : Tris :=
  xs.foldl (fun x p => addProduct x (a p.1) (b p.2)) s

def combine (s : Buffer) (a b : Columns) : Buffer :=
  ⟨fun k => terms a b (s.u k) (direct k),
    fun k => terms a b (s.w k) (wrapped k.castSucc)⟩

def pack (s : Buffer) : V :=
  .data 0 fun
    | 0 => array (fun k => (s.u k).1)
    | 1 => array (fun k => (s.u k).2.1)
    | 2 => array (fun k => (s.u k).2.2)
    | 3 => array (fun k => (s.w k).1)
    | 4 => array (fun k => (s.w k).2.1)
    | 5 => array (fun k => (s.w k).2.2)
    | _ => .empty

def triple (v : V) (f i : ℕ) : Tris :=
  (reg ((v.field f).part i),reg ((v.field (f+1)).part i),reg ((v.field (f+2)).part i))

def read (v : V) : Buffer :=
  ⟨fun i => triple v 0 i.val,fun i => triple v 3 i.val⟩

theorem read_eq (v : V) (s : Buffer)
    (hu : ∀ i : Fin 6, triple v 0 i.val = s.u i)
    (hw : ∀ i : Fin 5, triple v 3 i.val = s.w i) : read v = s := by
  exact congrArg₂ Buffer.mk (funext hu) (funext hw)

theorem read_pack (s : Buffer) : read (pack s) = s := by
  apply read_eq <;> intro i <;> fin_cases i <;> rfl

def clear (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 503,[] => some (.custom (dup (word 0)))
  | _,_ => none

def initial := (Code.evaluate (Code.plain clear) Code.avxZero 2 []).map read

theorem initial_run : initial = some empty := by
  change some (read _) = some empty
  congr 1
  apply read_eq <;> intro i <;> fin_cases i <;> rfl

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
