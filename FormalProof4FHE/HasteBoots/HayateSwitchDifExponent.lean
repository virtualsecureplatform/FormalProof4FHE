module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifCell
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifButterfly

@[expose] public section
/-! Execute WHIR's pow_u64 for the initial twiddle of each 2048-element
tile, including both branches of the low-bit test. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Exponent

abbrev Entry := Frame Unit

def callWith (op : Words.FieldOps) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 161,[.ptr p,.custom (.base x)] => do
    let .custom (.base y) := m.slots p | none
    some (.empty,m.write p (base (op.write .times y x)))
  | _,_ => (fieldCalls op id xs).map (·,m)

def call := callWith Words.fieldModel
def vm : Machine Data Unit := ⟨globals,call⟩
def sourceVM : Machine Data Unit := ⟨globals,callWith Words.fieldSource⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Words.fieldSource_eq]
  rfl

abbrev Path := Code.Path vm Code.difPow

def state (x : F) (n : ℕ) (acc : F) (pc : ℕ := 2) : Entry :=
  ⟨pc,[(1,base x),(2,.word n),(3,base acc)],()⟩

variable (x acc : F) (n : ℕ)

theorem positive (pos : 0 < n) : Path (state x n acc) 1 (state x n acc 3) := by
  intro b
  let m := (state x n acc).before vm Code.difPow b 0
  change Code.Entry.has _ (.atBlock (if decide (n > 0) then 3 else 4) m)
  rw [decide_eq_true pos]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem branch :
    Path (state x n acc 3) 1 (state x n acc (if decide (n%2 = 1) then 5 else 6)) := by
  intro b
  let m := (state x n acc 3).before vm Code.difPow b 0
  change Code.Entry.has _ (.atBlock (if decide (n &&& 1 = 1) then 5 else 6) m)
  rw [show n &&& 1 = n % 2 from Nat.and_two_pow_sub_one_eq_mod n 1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem square : Path (state x n acc 9) 2 (state (x*x) (n/2) acc) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.word (X := Data) (n >>> 1) = .word (n/2)
  rw [Nat.shiftRight_eq_div_pow,pow_one]

theorem bit (pos : 0 < n) :
    ∃ k ≤ 6, Path (state x n acc) k (state (x*x) (n/2) (acc*x^(n%2))) := by
  have start := (positive x acc n pos).trans (branch x acc n)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h] at start
    rw [h,pow_zero,mul_one]
    have skip : Path (state x n acc 6) 1 (state x n acc 9) :=
      fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    exact ⟨5,by decide,(start.trans skip).trans (square _ _ _)⟩
  · rw [h] at start
    rw [h,pow_one]
    have mul : Path (state x n acc 5) 2 (state x n (acc*x) 9) :=
      fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    exact ⟨6,le_rfl,(start.trans mul).trans (square _ _ _)⟩

theorem loop (k : ℕ) (h : n < 2^k) :
    Code.Total vm Code.difPow (state x n acc) (6*k+2) (fun v _ => v = base (acc*x^n)) := by
  induction k generalizing n x acc with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst n
    rw [pow_zero,mul_one]
    exact Code.Total.returned (v := base acc) (s := ()) (fun _ => rfl) rfl
  | succ k ih =>
    by_cases pos : 0 < n
    · obtain ⟨u,le,path⟩ := bit x acc n pos
      have lt : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h)
      have tail := ih (x*x) (acc*x^(n%2)) (n/2) lt
      rw [← pow_two,← pow_mul,mul_assoc,← pow_add,Nat.mod_add_div] at tail
      rw [← pow_two] at path
      exact tail.after path (m := 6*(k+1)+2) (by omega)
    · have eq : n = 0 := by omega
      subst n
      exact (ih x acc 0 (by positivity)).weaken (m := 6*(k+1)+2) (by omega)

def power (x : F) (n : ℕ) :=
  Code.evaluate sourceVM Code.difPow (1+(6*(n.log2+1)+2)) [base x,.word n]

theorem power_eq : power x n = some (base (x^n)) := by
  let e : Entry := ⟨0,[(1,base x),(2,.word n)],()⟩
  have pre : Path e 1 (state x n 1) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have done := (loop x 1 n _ Nat.lt_log2_self).after pre le_rfl
  obtain ⟨v,u,run,hv⟩ := done.use (o := .atBlock 0 (Code.args [base x,.word n] ()))
    ⟨rfl,rfl,rfl,rfl,trivial⟩
  unfold power Code.evaluate Code.eval Code.invoke
  rw [sourceVM_eq,run,hv,one_mul]
  rfl

end Exponent

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
