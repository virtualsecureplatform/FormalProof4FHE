module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseWrapper

@[expose] public section
/-! The fallback iterator keeps both input lengths. Zip stops at the
shorter slice. A successful next moves just the iterator cursor, while
add_assign writes the accumulator at a different address. -/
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

namespace Task
variable (t : Task)

def term (i : ℕ) := Packed.Mixed.term (t.a i) (t.x i)
def upto (i : ℕ) := ∑ j ∈ Finset.range i, t.term j

def pair (j : ℕ) : V := .pair (ext (row (t.a j))) (gold (t.x j).val)
def iter (i : ℕ) : V := .iter t.len t.pair i

variable (i : ℕ) (a : Sextic)

def loop : Entry Unit Unit := ⟨17,[(11,ext (row a)),(18,t.iter i)],()⟩

def pairAt : Entry Unit Unit :=
  ⟨19,(19,.present (t.pair i))::(t.loop (i+1) a).live,()⟩

def productAt : Entry Unit Unit :=
  ⟨24,(26,.ptr 11)::(27,ext (row (Packed.Mixed.scaled (t.a i) (t.x i))))::
    (t.loop (i+1) a).live,()⟩

def updatedSum := Coeff.mergeRow false a (Packed.Mixed.scaled (t.a i) (t.x i))

attribute [local irreducible] Coeff.scale Coeff.write Coeff.constant specialized

theorem begin_zip (get : ℕ → V) :
    Path wrapper wrapperBody (t.checked (.data 0 get)) 7 (t.loop 0 (Coeff.lift 0)) := by
  intro b
  let e := t.checked (.data 0 get)
  let m := e.before wrapper wrapperBody b 1
  have h : wrapper.run wrapperBody (e.start b) 2 =
      Code.resume 11 8 ((Coeff.constant false).map (·,m)) := by rfl
  rw [Coeff.zero_run] at h
  rw [show 7 = 2+5 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem next_pair (lt : i < t.len) :
    Path wrapper wrapperBody (t.loop i a) 1 (t.pairAt i a) := by
  intro b
  let m := (t.loop i a).before wrapper wrapperBody b 0
  change Entry.has _ (Code.resume 19 19
    (if i < t.len then some (.present (t.pair i),m.write 18 (t.iter (i+1)))
     else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem mult_pair : Path wrapper wrapperBody (t.pairAt i a) 2 (t.productAt i a) := by
  intro b
  let m := (t.pairAt i a).before wrapper wrapperBody b 1
  change Entry.has _ (Code.resume 27 24
    ((Coeff.scale [ext (row (t.a i)),gold (t.x i).val]).map (·,m)))
  rw [Coeff.scale_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem add_pair :
    Path wrapper wrapperBody (t.productAt i a) 2 (t.loop (i+1) (t.updatedSum i a)) := by
  intro b
  let e := t.productAt i a
  let m := e.before wrapper wrapperBody b 0
  have h : wrapper.run wrapperBody (e.start b) 1 = Code.resume 25 26
      ((Coeff.write (Coeff.assignBody false) (ext (row a))
        (ext (row (Packed.Mixed.scaled (t.a i) (t.x i))))).map fun z => (.empty,m.write 11 z)) := by
    rfl
  rw [Coeff.write_sum] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem zip_step (lt : i < t.len) :
    Path wrapper wrapperBody (t.loop i a) 5 (t.loop (i+1) (t.updatedSum i a)) :=
  ((t.next_pair i a lt).trans (t.mult_pair i a)).trans (t.add_pair i a)

theorem updated_value : value (t.updatedSum i a) = value a + t.term i := by
  rw [updatedSum,Coeff.merge_value,Packed.Mixed.scaled_value]
  rfl

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
