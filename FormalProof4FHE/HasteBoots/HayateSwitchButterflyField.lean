module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyDispatch
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSerialStep

@[expose] public section
/-! The concrete pair kernel realizes the field butterfly on any
lazy representatives. The caller supplies adjacent halves and keeps
the rest of the row unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

open Dif (writeAt dropAt Same)

def values (v : V) : Option Native.Row :=
  match v with
  | .vector _ get => some (goldValue ∘ read get)
  | _ => none

def onWords (n : ℕ) (x y : Seq) : Option (Native.Row × Native.Row) := do
  let (_,l,r,_) ← execute (array n x) (array n y)
  return (← values l,← values r)

theorem onWords_eq (n : ℕ) (x y : Seq)
    (large : 16 ≤ n) (align : 8 ∣ n) (fit : n < 2^64) :
    ∃ l r, onWords n x y = some (l,r) ∧
      Same n l (fun i => goldValue (x i) + goldValue (y i)) ∧
      Same n r (fun i => goldValue (x i) - goldValue (y i)) := by
  let t : Task := ⟨n,x,y⟩
  have ex : execute (array n x) (array n y) = some (.absent,t.left t.count,t.right t.count,()) :=
    t.execute_eq large align fit
  have size : t.count*8 = n := Nat.div_mul_cancel align
  rw [onWords,ex]
  refine ⟨goldValue ∘ changed addition x x y t.count,
    goldValue ∘ changed subtraction y x y t.count,rfl,?_,?_⟩
  · intro i hi
    rw [Function.comp_apply,changed,size,ite_eq_left hi,result,addition_eq]
    exact NativeGoldArithmetic.add_value _ _
  · intro i hi
    rw [Function.comp_apply,changed,size,ite_eq_left hi,result,subtraction_eq]
    exact NativeGoldArithmetic.sub_value _ _

theorem write_eq (v : Native.Row) (p n : ℕ) {x y : Native.Row} (same : Same n x y) :
    writeAt v p n x = writeAt v p n y := by
  funext j
  rw [writeAt,writeAt]
  split
  · exact same _ (by omega)
  · rfl

def run (p q n : ℕ) (v : Native.Row) : Option Native.Row :=
  if q = p+n then
    (onWords n (Native.represent (dropAt v p)) (Native.represent (dropAt v q))).map
      fun (l,r) => writeAt (writeAt v p n l) q n r
  else none

theorem run_eq (p q n : ℕ) (v : Native.Row) (adjacent : q = p+n)
    (large : 16 ≤ n) (align : 8 ∣ n) (fit : n < 2^64) :
    run p q n v = some (Dif.Serial.butterfly p q n v) := by
  obtain ⟨l,r,h,hl,hr⟩ := onWords_eq n
    (Native.represent (dropAt v p)) (Native.represent (dropAt v q)) large align fit
  rw [run,ite_eq_left adjacent,h,Option.map_some]
  dsimp only
  rw [write_eq _ _ _ hl,write_eq _ _ _ hr]
  have canon (a : Goldilocks) : goldValue (Wire.gold a) = a := Wire.gold_eq a
  simp only [Native.represent,dropAt,canon,Dif.Serial.butterfly,
    Dif.Serial.plus_eq,Dif.Serial.minus_eq]

theorem serial (d : ℕ) (v : Native.Row) (lo : 5 ≤ d) (hi : d ≤ 19) :
    run 0 (2^d) (2^d) v = some (Dif.Serial.sumDiff d v) := by
  have large : 2^4 ≤ (2^d : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
  have align : (2^3 : ℕ) ∣ 2^d := pow_dvd_pow 2 (by omega)
  exact run_eq _ _ _ _ (zero_add _).symm large align
    (Nat.pow_lt_pow_right (by decide) (by omega))

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
