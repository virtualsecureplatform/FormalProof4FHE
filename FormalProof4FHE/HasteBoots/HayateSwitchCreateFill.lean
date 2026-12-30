module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateWords

@[expose] public section
/-! A successful OsRng operation is modeled by the next bytes on an independent word stream. The extracted closure must return the filled borrow. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
variable (t : Supply) (size : ℕ)

def fillBytes := (first t (size/8)).flatMap wordBytes

def fresh : Machine Data Supply :=
  ⟨globals,fun id args m =>
    match id,args with
    | 83,[.ptr rng,.ptr p] => do
      let .data 0 _ := m.slots rng | none
      let .custom (.allocated n) := m.slots p | none
      if n % 8 = 0 then
        some (ok .absent,{m.write p (bytes (fillBytes m.state n)) with state := later m.state (n/8)})
      else none
    | 84,[v,.fn 85] => some (v,m)
    | _,_ => none⟩

def fill (capture : V) :=
  Code.mutate fresh Code.setupFill 2
    [capture,.pair (Code.borrow Code.setupFill) .empty] (.custom (.allocated size)) t

theorem fill_eq (capture : V) (k : ℕ) :
    fill t (k*8) capture =
      some (ok .absent,bytes ((first t k).flatMap wordBytes),later t k) := by
  let args : List V := [capture,.pair (Code.borrow Code.setupFill) .empty]
  let initial := Code.external Code.setupFill args (.custom (.allocated (k*8)))
  let m := Code.before fresh Code.setupFill 0 initial t
  let p := Code.setupFill.locals.length
  have step : Code.invoke fresh Code.setupFill 1 initial t =
      Code.resume 4 2
        (if k*8 % 8 = 0 then
          some (ok .absent,{m.write p (bytes (fillBytes t (k*8))) with state := later t (k*8/8)})
        else none) := rfl
  rw [fill,Code.mutate,Code.invoke_add _ _ 1 1,step,ite_eq_left (Nat.mul_mod_left _ _),
    fillBytes,Nat.mul_div_cancel _ (by decide : 0 < 8)]
  rfl

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
