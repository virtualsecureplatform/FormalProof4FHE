module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyField
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSerialStep

@[expose] public section
/-! Services and dispatch of fft_bit_reversed_ntt_serial_inplace.
Both branches run the extracted cache helper. The fallback receives
a snapshot of the current prefix and the caller copies it back only
after the helper returns. -/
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
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

namespace Serial

abbrev LookupFn := ℕ → F → Option V
abbrev BaseFn := ℕ → F → Row → Option (V × Row)

def dispatch (op : Words.FieldOps) (normalize : Base.Clean) (cache : LookupFn) (small : BaseFn) : Calls Data Row := fun id xs m =>
  match id,xs with
  | 498,[.word n,.custom (.base w)] => (cache n w).map (·,m)
  | 467,[.custom (.slice p n),.word h] => (Sweep.split p n h).map (·,m)
  | 499,[.custom (.slice p h),.custom (.slice q k)] =>
    if h = k then (Butterfly.run p q h m.state).map
      (fun v => (.absent,{m with state := v})) else none
  | 500,[v] | 101,[v] => some (v,m)
  | 501,[.custom (.table d _ tw),.custom (.slice p h)] =>
    if h = 2^d then (executeTransform d tw p h m.state).map
      (fun v => (.absent,{m with state := v})) else none
  | 161,[.ptr p,.custom (.base x)] => do
    let .custom (.base y) := m.slots p | none
    some (.absent,m.write p (base (op.write .times y x)))
  | 455,[.custom (.slice p k),.word n,.custom (.base w)] =>
    if k = n then do
      let (.custom (.slice start count),v) ← small n w (dropAt m.state p) | none
      some (vec count (dropAt v start),m)
    else none
  | _,_ => Base.vectorWith op normalize id xs m

def call := dispatch Words.fieldModel Base.same
def vm : Machine Data Row := ⟨globals,call cached Base.fallback⟩

def sourceVM : Machine Data Row := ⟨globals,dispatch Words.fieldSource Base.clean cached Base.fallback⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Words.fieldSource_eq,Base.clean_eq]
  rfl

abbrev Path := Code.Path vm Code.fftSerial
abbrev Total := Code.Total vm Code.fftSerial

def state (d : ℕ) (w : F) (a : Row) (pc : ℕ := 1) (xs : Live Data := []) : Frame Row :=
  ⟨pc,xs ++ [(2,base w),(3,slice 0 (2^d))],a⟩

variable (v : Row)

def hitPlan (d : ℕ) :=
  state (d+1) (generator (d+1)) v 6 [(4,.present (table d (generator (d+1))))]

def miss (w : F) := state 5 w v 7 [(4,.absent)]

theorem lookup (w : F) (x : V) (h : cached (2^d) w = some x) :
    Path (state d w v) 2 (state d w v 5 [(4,x)]) := by
  intro b
  let m := (state d w v).before vm Code.fftSerial b 1
  change Code.Entry.has _ (Code.resume 4 5 ((cached (2^d) w).map (·,m)))
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem full (lo : 5 ≤ d) (hi : d ≤ 19) :
    Path (state (d+1) (generator (d+1)) v) 3 (hitPlan v d) := by
  refine (lookup v _ _ (cache_hit lo hi)).trans (k := 1) ?_
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem short (w : F) : Path (state 5 w v) 3 (miss v w) := by
  refine (lookup (d := 5) v _ _ (stop w)).trans (k := 1) ?_
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def divided (d : ℕ) : Frame Row :=
  ⟨13,[(2,base (generator (d+1))),(4,.present (table d (generator (d+1)))),
       (9,table d (generator (d+1))),(15,.pair (slice 0 (2^d)) (slice (2^d) (2^d)))],v⟩

theorem split_result (d : ℕ) :
    Sweep.split 0 (2^(d+1)) (2^(d+1) >>> 1) =
      some (.pair (slice 0 (2^d)) (slice (2^d) (2^d))) := by
  rw [Nat.shiftRight_eq_div_pow,pow_one,pow_succ,Nat.mul_div_cancel _ (by decide),
    Nat.mul_two,Sweep.split_eq,zero_add]

theorem divide (d : ℕ) : Path (hitPlan v d) 2 (divided v d) := by
  intro b
  let m := (hitPlan v d).before vm Code.fftSerial b 1
  change Code.Entry.has _ (Code.resume 15 13 ((Sweep.split 0 (2^(d+1)) (2^(d+1) >>> 1)).map (·,m)))
  rw [split_result]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Serial

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
