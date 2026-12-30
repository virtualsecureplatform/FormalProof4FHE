module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseOutput
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedDot
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBaseDispatch

@[expose] public section
/-! Release dispatch for the mixed dot product. Slice inputs retain
independent lengths. Only the sextic view reaches the vector kernel.
The three entry feature conditions are constants in this extraction. -/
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

namespace BaseDot
open Source.Code (Entry Path Total)

def readGold (v : V) : GoldWord :=
  match v.field 0 with
  | .word n => trunc n
  | _ => 0

theorem read_gold (x : GoldWord) : readGold (gold x.val) = x := by
  change trunc x.val = _
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

def kernels (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 322,[.vector n _] | 291,[.vector n _] => some (.word n)
  | 323,[.word n,.word m] => some (.word (min n m))
  | 527,[w,x,.word n] => rows w x n
  | 528,[f] => collect (entry (capture (f.field 0)))
  | 535,[.vector n w,.vector m x] =>
    (Packed.Mixed.Task.mk n m (unpackRow ∘ w) (readGold ∘ x)).run.map row
  | 536,[f] => collect (copy (capture (f.field 0)))
  | _,_ => none

abbrev selector := Code.plain kernels
abbrev program := Code.selectBase

namespace Task
variable (t : Task)

def inputs := [t.weights,t.scalars]
def vector := Packed.Mixed.Task.mk t.n t.m t.a t.x

theorem vector_eq : kernels 535 t.inputs = t.vector.run.map row := by
  change (Packed.Mixed.Task.mk t.n t.m (fun i => unpackRow (row (t.a i)))
    (fun i => readGold (gold (t.x i).val))).run.map row = _
  simp only [Dot.read_row,read_gold]
  rfl

def branch (pc : ℕ) : Entry Unit Unit :=
  ⟨pc,[(1,t.weights),(2,t.scalars),(3,.word t.len)],()⟩

theorem bound :
    (t.branch (if decide (t.len ≥ 2^30) then 7 else 8)).has
      (Code.invoke selector program 4 t.inputs ()) :=
  ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem choose (fit : t.len < 2^30) :
    (t.branch (if decide (t.len ≥ 32) then 10 else 11)).has
      (Code.invoke selector program 5 t.inputs ()) := by
  have ok := t.bound
  rw [decide_eq_false (Nat.not_le_of_lt fit)] at ok
  obtain ⟨b,h⟩ := Code.Entry.restart ok
  rw [Code.invoke_add _ _ 4 1,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sextic : Path selector program (t.branch 10) 11 (t.branch 50) := by
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
