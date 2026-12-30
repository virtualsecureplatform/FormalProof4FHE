module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedSelect

@[expose] public section
/-! Follow the two transparent-wrapper slice views and the Some
branch of specialized_dot_ext. This instantiation of declaration 25
cannot reach the generic fallback or its zero accumulator. -/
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
namespace Tile
open Source.Code (Entry Path Total)

def extRows (n : ℕ) (a : Rows) : V :=
  .vector n fun i => .data 0 fun j => if j = 0 then row (a i) else .empty

def selectCall (id : ℕ) (xs : List V) :=
  if id = 212 then Code.evaluate Task.selector Task.program 9 xs else none

def specialized (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 83,[.vector n get] => some (.vector n (fun i => (get i).field 0))
  | 84,_ => Code.evaluate (Code.plain selectCall) Code.specializedDot 2 xs
  | _,_ => none

namespace Task
variable (t : Task)

def wrapped := [extRows t.n t.a,extRows t.m t.b]
def extension :=
  (Code.evaluate (Code.plain specialized) Code.extensionDot 5 t.wrapped).map
    (fun v => Output.unpackRow (v.field 0))

attribute [local irreducible] kernels tail

theorem specialized_run {y : Sextic} (h : t.choice = some y) :
    ∃ get, specialized 84 t.args = some (.data 1 get) ∧ get 0 = row y := by
  let vm := Code.plain selectCall
  let m := Code.before vm Code.specializedDot 0 t.args ()
  have r : Code.invoke vm Code.specializedDot 1 t.args () = Code.resume 3 2
      ((Code.evaluate selector program 9 t.args).map (·,m)) := by rfl
  rw [t.select_run h] at r
  change ∃ get, (Code.eval vm Code.specializedDot 2 t.args ()).map Prod.fst =
      some (.data 1 get) ∧ _
  rw [Code.eval,Code.invoke_add _ _ 1 1,r]
  exact ⟨_,rfl,rfl⟩

theorem extension_run {y : Sextic} (h : t.choice = some y) :
    t.extension = some y := by
  obtain ⟨get,r,hy⟩ := t.specialized_run h
  let vm := Code.plain specialized
  let m := Code.before vm Code.extensionDot 2 t.wrapped ()
  have first : Code.invoke vm Code.extensionDot 3 t.wrapped () = Code.resume 3 6
      ((specialized 84 t.args).map (·,m)) := by rfl
  rw [r] at first
  rw [extension,Code.evaluate,Code.eval,Code.invoke_add _ _ 3 2,first]
  change some (Output.unpackRow (get 0)) = some y
  rw [hy,read_row]

theorem extension_value (fit : t.limit ≤ 2^63) :
    t.extension.map value = some (t.upto t.limit) := by
  obtain ⟨y,r,hy⟩ := t.choice_value fit
  rw [t.extension_run r,Option.map_some,hy]

theorem raw_dot (n m : ℕ) (a b : Rows) (fit : min n m ≤ 2^63) :
    (Task.mk n m a b).extension.map value =
      some (∑ i ∈ Finset.range (min n m), value (a i) * value (b i)) :=
  (Task.mk n m a b).extension_value fit

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
