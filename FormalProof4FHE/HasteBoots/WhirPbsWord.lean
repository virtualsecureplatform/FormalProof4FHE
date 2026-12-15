module
public import FormalProof4FHE.HasteBoots.WhirPbsCase

@[expose] public section
/-! Construct the gate memory and fill a masked word from its canonical
integer representative. The auxiliary pad memory is arbitrary. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsWord
open NativeFields (Goldilocks goldilocksModulus)
open WhirGoldFour (K basis)
open WhirOtp (Memory pad)
open WhirGateLayout (Circuit affine)
open WhirGateCubic (Correct)
open WhirAuxBuilder
open WhirPbsEmit
open WhirPulled (lift)
open WhirRadixRows (read_sub slice packed digit)
noncomputable section

variable {r m k n : ℕ} {c : Circuit r m k} {a g : Memory}

def memory (c : Circuit r m k) (a : Memory) : Memory := fun j =>
  if h : j / 4 < m+1 then
    let t := c.gates ⟨j/4,h⟩
    basis.equivFun (affine a t.a * affine a t.b + pad a t.offset) ⟨j%4,by omega⟩
  else 0

theorem correct (c : Circuit r m k) (a : Memory) : Correct c a (memory c a) := by
  intro i
  rw [eq_sub_iff_add_eq,eq_comm,pad,LinearEquiv.symm_apply_eq]
  funext u
  have d : (i.val*4+u.val)/4 = i.val := by omega
  have l : (i.val*4+u.val)%4 = u.val := by omega
  simp [memory,d,l,i.isLt]

def mask (a : Memory) (p : Cell) (v : K) : Cell := { p with value := v + pad a p.off }

theorem unmasked (p : Cell) (v : K) : unmask a (mask a p v) = v := by
  simp [unmask,mask]

def bits (x : Goldilocks) (i : Fin 64) := x.val / 2^i.val % 2

theorem small (x : Goldilocks) (i : Fin 64) : bits x i < 2 := Nat.mod_lt _ (by decide)

theorem reconstruct (x : Goldilocks) : RadixCanonicity.value 2 (bits x) = x.val := by
  have h := RadixCanonicity.value_mod_digits 2 x.val 64
  have lt : x.val < 18446744069414584321 := x.val_lt
  rw [Nat.div_eq_of_lt (show x.val < 2^64 by omega),mul_zero,add_zero] at h
  exact h

def gap (x : Goldilocks) : K := ((4294967295 : ℕ) : K) - ((x.val / 2^32 : ℕ) : K)
def low (x : Goldilocks) : K := ((x.val % 2^32 : ℕ) : K)

theorem guard (x : Goldilocks) : gap x * (low x / gap x) = low x := by
  by_cases h : gap x = 0
  · have e : ((4294967295 : ℕ) : Goldilocks) = ((x.val / 2^32 : ℕ) : Goldilocks) := by
      apply lift.injective
      rw [map_natCast,map_natCast]
      exact sub_eq_zero.mp h
    have lt : x.val < 18446744069414584321 := x.val_lt
    have eq := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by decide),ZMod.val_natCast_of_lt (show x.val / 2^32 < goldilocksModulus from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.val_lt)] at eq
    rw [h,zero_mul,low,show x.val % 2^32 = 0 by omega,Nat.cast_zero]
  · exact mul_div_cancel₀ _ h

def fillBits (a : Memory) (x : Goldilocks) (ps : Fin 64 → MulRow m) (i : Fin 64) : MulRow m :=
  { ps i with left := mask a (ps i).left (bits x i) }

def fill (a : Memory) (x : Goldilocks) : Wire m → Wire m
  | .literal _ => .literal x
  | .hidden ps p => .hidden (fillBits a x ps)
      { p with left := mask a p.left (gap x), right := mask a p.right (low x / gap x) }

theorem read_slice (a g : Memory) (x : Goldilocks) (ps : Fin 64 → MulRow m) (i w : ℕ) :
    value a g (slice (word (fillBits a x ps)) i w) = ((x.val / 2^i % 2^w : ℕ) : K) := by
  have read (j : Fin 64) : value a g (word (fillBits a x ps) j) = bits x j := by
    rw [word,read_cell]
    exact unmasked _ _
  rw [packed (small x) read,reconstruct]

theorem read_digit (a g : Memory) (x : Goldilocks) (w : Wire m) (b j : ℕ) :
    value a g (digit (source (fill a x w)) b j) =
      lift ((x.val / (2^b)^j % 2^b : ℕ) : Goldilocks) := by
  cases w with
  | literal => rw [fill,source,digit,read_constant,map_natCast]
  | hidden => rw [fill,source,digit,read_slice,map_natCast,pow_mul]

def Zero (a g : Memory) (b : Block m) := ∀ y ∈ b.rows, value a g y = 0

theorem combine {u v : Block m} (hu : Zero a g u) (hv : Zero a g v) : Zero a g (join u v) := by
  intro y hy
  exact (List.mem_append.mp hy).elim (hu y) (hv y)

theorem allRows {f : Fin n → Block m} (h : ∀ i, Zero a g (f i)) : Zero a g (batch f) := by
  intro y hy
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact h i y mem

theorem same {x y : Linear m} (h : value a g x = value a g y) : Zero a g (equate x y) := by
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  rw [read_sub,h,sub_self]

theorem bit_zero (ok : Correct c a g) (x : Goldilocks) (ps : Fin 64 → MulRow m) (i : Fin 64)
    (h : Present c (bit (fillBits a x ps i))) : Zero a g (bit (fillBits a x ps i)) := by
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  rw [read_sub,read_cell,read_output a g ok _ (h.1 _ List.mem_cons_self)]
  change unmask a (mask a (ps i).left (bits x i)) -
    unmask a (mask a (ps i).left (bits x i)) * unmask a (mask a (ps i).left (bits x i)) = 0
  rw [unmasked]
  have lt := small x i
  interval_cases e : bits x i <;> simp

theorem satisfied (ok : Correct c a g) {u : Linear m} {x : Goldilocks} (w : Wire m)
    (read : value a g u = lift x) (h : Present c (emit u (fill a x w))) :
    Zero a g (emit u (fill a x w)) := by
  cases w with
  | literal => exact same (read.trans (read_constant _ _ _).symm)
  | hidden ps p =>
    obtain ⟨s,t⟩ := WhirPbsEmit.split h
    refine combine (allRows fun i => bit_zero ok x ps i (atIndex s i)) ?_
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have lt : x.val < 18446744069414584321 := x.val_lt
    rcases hz with rfl|rfl|rfl
    · rw [read_sub,read,read_slice,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (show x.val < 2^64 by omega),
        ← map_natCast lift,ZMod.natCast_zmod_val,sub_self]
    · rw [read_sub,read_sub,read_constant,read_slice,Nat.mod_eq_of_lt (show x.val / 2^32 < 2^32 by omega),
        read_cell,unmasked]
      exact sub_self _
    · rw [read_sub,read_slice,pow_zero,Nat.div_one,read_output a g ok _ (t.1 _ List.mem_cons_self),
        unmasked,unmasked,guard]
      exact sub_self _

end
end FormalProof4FHE.HasteBoots.WhirPbsWord
