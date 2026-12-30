module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitView

@[expose] public section
/-! The projected window contains exactly one row of the public weights.
Both endpoints are computed by the release wrapping operations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 720000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
variable {enc : Encoder p}

def slice (n : ℕ) (f : ℕ → V) (l r : ℕ) : Option V :=
  if l ≤ r ∧ r ≤ n then
    some (.vector (r-l) fun j => if j < r-l then f (l+j) else .empty)
  else none

theorem slice_eq (w : Fin n → Fin d → Goldilocks) (i : Fin n) :
    slice (n*d) (cells (flatten w)) (i.val*d) ((i.val+1)*d) = some (vec (w i)) := by
  have le := Nat.mul_le_mul_right d i.isLt
  have eq : (i.val+1)*d - i.val*d = d := by rw [Nat.succ_mul,Nat.add_sub_cancel_left]
  rw [slice,ite_eq_left ⟨Nat.mul_le_mul_right d (Nat.le_succ i.val),le⟩,eq,vec]
  congr 2
  funext j
  by_cases h : j < d
  · rw [ite_eq_left h]
    let k := finProdFinEquiv (i,⟨j,h⟩)
    have addr : i.val*d+j = k.val := by simp [k,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [addr,cells_eq]
    simp [k,flatten,cells,h]
  · simp [h,cells]

def windowCall : ℕ → List V → Option V
  | 358,[.vector n f,r] => do
    let .word l := r.field 0 | none
    let .word h := r.field 1 | none
    slice n f l h
  | _,_ => none

def window (v : V) (i : ℕ) :=
  Code.evaluate (Code.plain windowCall) Code.window 4 [v,.word i]

def edges (w : Fin n → Fin d → Goldilocks) (i : ℕ) :=
  let size := (d+1+2^64-1) % 2^64
  slice (n*d) (cells (flatten w)) (i*size % 2^64) (((i+1) % 2^64)*size % 2^64)

theorem edges_eq (ok : Fits enc) (i : p.Col) :
    edges enc.a i = some (vec (enc.a i)) := by
  have lt : enc.width < 2^64 := Nat.lt_of_succ_lt ok.width
  have size : (enc.width+1+2^64-1) % 2^64 = enc.width := by
    rw [show enc.width+1+2^64-1 = enc.width+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
  have hi := lt_of_le_of_lt (Nat.mul_le_mul_right enc.width i.isLt) ok.total
  have lo := lt_of_le_of_lt (Nat.mul_le_mul_right enc.width i.isLt.le) ok.total
  unfold edges
  dsimp only
  rw [size,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt (lt_of_le_of_lt i.isLt (domain ok)),
    Nat.mod_eq_of_lt hi]
  exact slice_eq _ _

theorem window_step (call : ℕ → List V → Option V) (xs : List V) (enc : Encoder p)
    (i : p.Col) (eq : xs = [view enc,.word i.val]) :
    let vm := Code.plain call
    let m := Code.before vm Code.window 2 xs ()
    Code.invoke vm Code.window 3 xs () =
      Code.resume 22 7 ((call 358 [m.slots 23,m.slots 24]).map (·,m)) := by
  subst xs
  rfl

def result (i : ℕ) (w : V) (v : V) :=
  v.field 0 = .word i ∧ v.field 1 = w ∧ v.field 2 = .flag true

theorem window_last (m : Locals Goldilocks Unit) (i : ℕ) (w : Fin n → Goldilocks)
    (h : m.slots 19 = .word i) (b : m.slots 5 = .flag true) :
    ∃ v : V, (Code.plain windowCall).run Code.window
        (Code.resume 22 7 ((some (vec w)).map (·,m))) 1 = .returned v () ∧
      result i (vec w) v := by
  let z := m.write 22 (vec w)
  let before := Code.Entry.before (⟨7,[],()⟩ : Code.Entry Goldilocks Unit)
    (Code.plain windowCall) Code.window z.slots 0
  refine ⟨before.slots 0,rfl,?_,rfl,?_⟩
  · exact h
  · exact b


theorem checked_row (ok : Fits enc) (i : p.Col) (v r : V)
    (hv : v = vec (flatten enc.a))
    (hl : r.field 0 = .word ((i.val*((enc.width+1+2^64-1) % 2^64)) % 2^64))
    (hr : r.field 1 = .word (((i.val+1) % 2^64 * ((enc.width+1+2^64-1) % 2^64)) % 2^64)) :
    windowCall 358 [v,r] = some (vec (enc.a i)) := by
  rw [hv,vec,windowCall,hl,hr]
  exact edges_eq ok i

theorem finish_window (q : V) (i : ℕ) (w : Fin n → Goldilocks)
    (m : Locals Goldilocks Unit) (r : Option V)
    (step : Code.invoke (Code.plain windowCall) Code.window 3 [q,.word i] () =
      Code.resume 22 7 (r.map (·,m))) (h : r = some (vec w))
    (hi : m.slots 19 = .word i) (hb : m.slots 5 = .flag true) :
    ∃ v : V, window q i = some v ∧ result i (vec w) v := by
  unfold window Code.evaluate Code.eval
  rw [Code.invoke_add _ _ 3 1,step,h]
  obtain ⟨v,hv,hout⟩ := window_last m i w hi hb
  rw [hv]
  exact ⟨v,rfl,hout⟩

theorem window_eq (ok : Fits enc) (i : p.Col) :
    ∃ v : V, window (view enc) i = some v ∧ result i (vec (enc.a i)) v := by
  let xs : List V := [view enc,.word i.val]
  let m := Code.before (Code.plain windowCall) Code.window 2 xs ()
  exact finish_window _ _ _ m (windowCall 358 [m.slots 23,m.slots 24])
    (window_step windowCall xs enc i rfl) (checked_row ok i _ _ rfl rfl rfl) rfl rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
