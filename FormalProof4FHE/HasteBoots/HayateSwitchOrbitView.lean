module
public import FormalProof4FHE.HasteBoots.ConcreteNTTBitReverse
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeOrbit
public import FormalProof4FHE.HasteBoots.HayateSwitchLaneRange

@[expose] public section
/-! Goldilocks vectors in the projected encoder. Row-major weights and the
64-bit masked column index are checked separately from the field operations. -/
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
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


abbrev V := Cell Goldilocks

def cells (f : Fin n → Goldilocks) (i : ℕ) : V :=
  if h : i < n then .custom (f ⟨i,h⟩) else .empty

def vec (f : Fin n → Goldilocks) : V := .vector n (cells f)

theorem cells_eq (f : Fin n → Goldilocks) (i : Fin n) : cells f i.val = .custom (f i) :=
  dite_eq_left i.isLt

def value : V → Option Goldilocks
  | .custom x => some x
  | _ => none

def get (v : V) (i : ℕ) : Option V :=
  match v with
  | .vector n f => if i < n then some (f i) else none
  | _ => none

theorem get_eq (f : Fin n → Goldilocks) (i : Fin n) : get (vec f) i.val = some (.custom (f i)) := by
  simp only [get,vec,i.isLt,ite_true,cells_eq]

def flatten (w : Fin n → Fin d → Goldilocks) (i : Fin (n*d)) :=
  Function.uncurry w (finProdFinEquiv.symm i)

def view (enc : Encoder p) : V :=
  .data 0 fun
    | 0 => .word p.k
    | 1 => .word p.n
    | 2 => .custom enc.g
    | 3 => .data 1 fun i => if i = 0 then .word (enc.width+1) else .empty
    | 4 => vec (flatten enc.a)
    | _ => .empty

structure Fits (enc : Encoder p) : Prop where
  pow : p.n = 2^p.n.log2
  bits : 0 < p.n.log2 ∧ p.n.log2 < 64
  width : enc.width + 1 < 2^64
  total : p.n * enc.width < 2^64
  length : p.k ≤ p.n

theorem domain {enc : Encoder p} (ok : Fits enc) : p.n < 2^64 :=
  ok.pow.trans_lt (Nat.pow_lt_pow_right (by decide) ok.bits.2)

theorem stage_fits (a : Setup) (j : Fin 6) : Fits (encoding (E := K) liveRoots a j) := by
  constructor <;> simp only [plan,encoding] <;> fin_cases j <;> decide +kernel

def masked (n i u : ℕ) := (((i+1) % 2^64 + u) % 2^64) &&& ((n+2^64-1) % 2^64)

theorem masked_eq {enc : Encoder p} (ok : Fits enc) (i : p.Col) (u : ℕ) :
    masked p.n i.val u = (i.val + 1 + u) % p.n := by
  have hn := domain ok
  have pos := p.pos
  have mod : ((p.n+2^64-1) % 2^64) = p.n - 1 := by
    rw [show p.n+2^64-1 = p.n-1+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have dv : p.n ∣ 2^64 := by
    exact dvd_of_eq ok.pow |>.trans (pow_dvd_pow 2 ok.bits.2.le)
  have key (x : ℕ) : x &&& (p.n-1) = x % p.n := by
    conv => lhs; arg 2; lhs; rw [ok.pow]
    rw [Nat.and_two_pow_sub_one_eq_mod,← ok.pow]
  rw [masked,mod,key,Nat.mod_mod_of_dvd _ dv,Nat.mod_eq_of_lt
    (show i.val + 1 < 2^64 from lt_of_le_of_lt i.isLt hn)]

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
