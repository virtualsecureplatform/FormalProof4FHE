module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeSetup
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchMaterial

@[expose] public section
/-! Recover both ordered geometry slices and the two word counts directly from the setup extraction. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)


structure Geometry where
  k : ℕ
  rows : ℕ
  rate : ℕ
  width : ℕ
  samples : ℕ
  draws : ℕ

def indices : Bool → List (Fin 6)
  | false => [0,1]
  | true => [2,3,4,5]

def geometryAt (i : Fin 6) : Geometry :=
  let s := stage i
  ⟨s.K,2^depth i,s.rate,s.w,s.samples,s.draws⟩

def geometry (role : Bool) :=
  Code.evaluate (Code.plain (X := Unit) (fun _ _ => none)) Code.geometry 2 [.flag role]

def number {X : Type} : Cell X → Option ℕ
  | .word n => some n
  | _ => none

def parse (v : Cell Unit) : Option Geometry := do
  pure ⟨← number (v.field 0),← number (v.field 1),← number (v.field 2),
    ← number (v.field 3),← number (v.field 4),← number (v.field 5)⟩

def profile (role : Bool) : Option (List Geometry) := do
  let .vector n f ← geometry role | none
  (List.range n).mapM fun i => parse (f i)

theorem profile_eq (role : Bool) : profile role = some ((indices role).map geometryAt) := by
  cases role <;> rfl

def contribution (cap v : Cell Unit) :=
  Code.evaluate (Code.plain (fun _ _ => none)) Code.countWords 1 [cap,.pair v .empty]

def countCall : ℕ → List (Cell Unit) → Option (Cell Unit)
  | 0,[.flag role] => geometry role
  | 4,[.vector n f] => some (.iter n f 0)
  | 5,[.iter n f 0,cap] => some (.iter n (fun i => (contribution cap (f i)).getD .empty) 0)
  | 6,[.iter n f 0] => do
    let xs ← (List.range n).mapM fun i => number (f i)
    pure (.word (xs.sum % 2^64))
  | _,_ => none

def count (role : Bool) :=
  (Code.evaluate (Code.plain countCall) Code.setupCount 5 [.flag role]).bind number

def wordCount (role : Bool) := ((indices role).map Parameters.count).sum

theorem count_eq (role : Bool) : count role = some (wordCount role) := by
  cases role <;> rfl

theorem switching : wordCount false = 73728 := by decide +kernel
theorem rotation : wordCount true = 8421376 := by decide +kernel

theorem both : wordCount false + wordCount true = Parameters.total := by
  rw [switching,rotation,Parameters.total_eq]

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
