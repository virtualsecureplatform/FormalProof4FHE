module
public import FormalProof4FHE.HasteBoots.WhirRadixRows

@[expose] public section
/-! Goldilocks coefficient rows for negacyclic products and canonical
key switching. Only the public output coordinates need extraction rows. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsRows
open NativeFields (Goldilocks goldilocksModulus)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirAuxBuilder (Linear add constant scale total value read_total read_add read_constant read_scale)
open WhirPulled (lift)
open WhirRadixRows (Source Valid Linked digit Equal equal read_digit)
open NativeBlindRotation (Cipher Poly)
noncomputable section

abbrev Vector (m n : ℕ) := Fin n → Linear m
abbrev State (m n : ℕ) := Bool → Vector m n
abbrev Ciphertext := NativePublic.Ciphertext goldilocksModulus
abbrev Acc := Cipher goldilocksModulus
abbrev Key := NativeKeySwitch.Key goldilocksModulus

variable {m n d k rows levels : ℕ} {c : Circuit rows m k} {a g : Memory}

def Reads (a g : Memory) (w : State m n) (x : Acc n) :=
  ∀ h i, value a g (w h i) = lift (x h i)

def coefficient (key : Poly goldilocksModulus n) (out i : Fin n) : Goldilocks :=
  ∑ j : Fin n, if (i.val + j.val) % n = out.val then
    if i.val + j.val < n then key j else -key j else 0

def convolution (x : Vector m n) (key : Poly goldilocksModulus n) (out : Fin n) : Linear m :=
  total fun i => scale (lift (coefficient key out i)) (x i)

theorem read_convolution {w : Vector m n} {x : Poly goldilocksModulus n}
    (read : ∀ i, value a g (w i) = lift (x i)) (key : Poly goldilocksModulus n) (out : Fin n) :
    value a g (convolution w key out) = lift (NativeBlindRotation.mul x key out) := by
  rw [convolution,read_total,NativeBlindRotation.mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_scale,read,← map_mul,coefficient,Finset.sum_mul]
  apply congrArg lift
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_comm]

def increment (bits : ℕ) (key : Key n levels) (src : Fin n → Source m) : State m n :=
  fun h i => total fun j : Fin levels =>
    convolution (fun t => digit (src t) bits j.val) (key j h) i

theorem read_increment (ok : Valid c a g) {src : Fin n → Source m} {w : Vector m n}
    {x : Poly goldilocksModulus n} (link : ∀ i, Linked c (w i) (src i))
    (read : ∀ i, value a g (w i) = lift (x i)) (bits : ℕ) (key : Key n levels) :
    Reads a g (increment bits key src) (fun h i => ∑ j : Fin levels,
      NativeBlindRotation.mul (NativeBlindRotation.digit bits j x) (key j h) i) := by
  intro h i
  rw [increment,read_total,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact read_convolution (fun t => read_digit ok (link t) (read t) bits j.val)
    (key j h) i

variable [NeZero n]

def Switch (c : Circuit rows m k) (bits : ℕ) (key : Key n levels) (shape : d ≤ n)
    (w : State m n) (out : Ciphertext d) (src : Fin n → Source m) :=
  let inc := increment bits key src
  (∀ i, Linked c (scale (-1) (w false i)) (src i)) ∧
  (∀ i : Fin d, if h : i.val = 0 then
      Equal c (inc false NativeKeySwitch.zeroIndex) (constant (lift (out.mask i)))
    else Equal c (inc false ⟨n-i.val,by have := i.isLt; omega⟩) (constant (lift (-out.mask i)))) ∧
  Equal c (add (inc true NativeKeySwitch.zeroIndex) (w true NativeKeySwitch.zeroIndex))
    (constant (lift out.body))

theorem switched (ok : Valid c a g) {bits : ℕ} {key : Key n levels} {shape : d ≤ n}
    {w : State m n} {acc : Acc n} {out : Ciphertext d} {src : Fin n → Source m}
    (read : Reads a g w acc) (check : Switch c bits key shape w out src) :
    out = NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key acc) := by
  obtain ⟨link,mask,body⟩ := check
  have neg (i : Fin n) : value a g (scale (-1) (w false i)) = lift ((-acc false) i) := by
    rw [read_scale,read,Pi.neg_apply,map_neg,neg_one_mul]
  have inc : Reads a g (increment bits key src) (CanonicalKeySwitch.increment bits key (acc false)) :=
    read_increment ok link neg bits key
  apply CanonicalKeySwitch.extract_of_constraints
  constructor
  · intro i
    specialize mask i
    split
    next h =>
      rw [dite_eq_left h] at mask
      have eq := equal ok mask
      rw [inc,read_constant] at eq
      exact lift.injective eq
    next h =>
      rw [dite_eq_right h] at mask
      have eq := equal ok mask
      rw [inc,read_constant] at eq
      exact lift.injective eq
  · have eq := equal ok body
    rw [read_add,inc,read,read_constant,← map_add] at eq
    exact eq_sub_of_add_eq (lift.injective eq)

end
end FormalProof4FHE.HasteBoots.WhirPbsRows
