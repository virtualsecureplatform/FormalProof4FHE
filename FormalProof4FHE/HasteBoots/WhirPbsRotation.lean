module
public import FormalProof4FHE.HasteBoots.WhirPbsRows

@[expose] public section
/-! Each round names its own output wires. Checking the next round never
requires expanding the expressions for all preceding rounds. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsRotation
open NativeFields (Goldilocks goldilocksModulus)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirAuxBuilder (Linear add constant scale total value read_total read_add read_constant read_scale)
open WhirPulled (lift)
open WhirRadixRows (Source Valid Linked Equal equal sub read_sub)
open WhirPbsRows (State Reads Acc increment read_increment)
open NativeBlindRotation (rotate step run Control Controls)
noncomputable section

variable {m n k rows levels : ℕ} {c : Circuit rows m k} {a g : Memory}

def rotation (e : ℕ) (w : Fin n → Linear m) (i : Fin n) : Linear m :=
  total fun j : Fin n =>
    let target := (j.val + e) % (2 * n)
    if target < n then
      if i.val = target then w j else constant 0
    else if i.val + n = target then scale (-1) (w j) else constant 0

theorem read_rotation {w : Fin n → Linear m} {x : Fin n → Goldilocks}
    (read : ∀ i, value a g (w i) = lift (x i)) (e : ℕ) (i : Fin n) :
    value a g (rotation e w i) = lift (rotate e x i) := by
  rw [rotation,read_total,rotate,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  split_ifs <;> simp [read,read_constant,read_scale]

abbrev Sources (m n : ℕ) := Bool → Fin n → Source m

def difference (e : ℕ) (w : State m n) : State m n :=
  fun h i => sub (rotation e (w h) i) (w h i)

def update (bits : ℕ) (key : Control goldilocksModulus n levels)
    (w : State m n) (src : Sources m n) : State m n :=
  fun h i => add (w h i) (add (increment bits (key true) (src true) h i)
    (increment bits (key false) (src false) h i))

theorem read_step (ok : Valid c a g) {bits e : ℕ} {key : Control goldilocksModulus n levels}
    {w u : State m n} {src : Sources m n} {x : Acc n} (read : Reads a g w x)
    (link : ∀ h i, Linked c (difference e w h i) (src h i))
    (write : ∀ h i, Equal c (u h i) (update bits key w src h i)) :
    Reads a g u (step bits key e x) := by
  have diff : Reads a g (difference e w) ((fun h => rotate e (x h)) - x) := by
    intro h i
    rw [difference,read_sub,read_rotation (read h),read,Pi.sub_apply,Pi.sub_apply,map_sub]
  have each (h : Bool) := read_increment ok (link h) (diff h) bits (key h)
  intro h i
  rw [equal ok (write h i),update,read_add,read_add,each true h i,each false h i,read]
  simp only [step,Pi.add_apply,NativeBlindRotation.externalProduct,Fintype.sum_bool,map_add]

def Chain (c : Circuit rows m k) (bits : ℕ) :
    Controls goldilocksModulus n levels → State m n →
      List (Sources m n × State m n) → State m n → Prop
  | [], w, [], last => last = w
  | (key,e)::rest, w, (src,u)::more, last =>
    (∀ h i, Linked c (difference e w h i) (src h i)) ∧
    (∀ h i, Equal c (u h i) (update bits key w src h i)) ∧
    Chain c bits rest u more last
  | _, _, _, _ => False

theorem chain (ok : Valid c a g) {bits : ℕ} {keys : Controls goldilocksModulus n levels}
    {w last : State m n} {path : List (Sources m n × State m n)} {x : Acc n}
    (read : Reads a g w x) (check : Chain c bits keys w path last) :
    Reads a g last (run bits keys x) := by
  induction keys generalizing w path x with
  | nil =>
    cases path with
    | nil => rw [show last = w from check,run]; exact read
    | cons => exact False.elim check
  | cons head tail ih =>
    obtain ⟨key,e⟩ := head
    cases path with
    | nil => exact False.elim check
    | cons pair more =>
      obtain ⟨src,u⟩ := pair
      rw [Chain] at check
      exact ih (read_step ok read check.1 check.2.1) check.2.2

def initial (x : Acc n) : State m n := fun h i => constant (lift (x h i))

theorem read_initial (x : Acc n) : Reads a g (initial (m := m) x) x :=
  fun _ _ => read_constant _ _ _

def bias (w : State m n) : State m n :=
  fun h i => if h && (i.val == 0) then
    add (w h i) (constant (lift ((goldilocksModulus / 8 : ℕ) : Goldilocks))) else w h i

theorem read_bias {w : State m n} {x : Acc n} (read : Reads a g w x) :
    Reads a g (bias w) (NativePBS.bias x) := by
  intro h i
  unfold bias NativePBS.bias
  split
  · rw [read_add,read_constant,read,map_add]
  · exact read h i

end
end FormalProof4FHE.HasteBoots.WhirPbsRotation
