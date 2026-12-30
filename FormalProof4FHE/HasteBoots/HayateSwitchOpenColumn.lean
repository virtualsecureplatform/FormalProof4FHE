module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideSpecial
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenOrder

@[expose] public section
/-! The two nested calls in the extension-column iterator. The
outer closure selects the base dot product or the sextic zip. The
fold step decodes one slice and updates the running sum. -/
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

namespace Columns
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open WhirMultiProof (baseValue)
variable {n d width : ℕ}


inductive Item where
  | scalar (x : K)
  | fields (xs : List K)
  | raw (xs : List Raw)
  | indices (is : List ℕ)
  | chunks (xs : List (List Raw))
  | zipped (xs : List (K × List Raw))

abbrev V := Cell Item

def stepPrim (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 439,[.custom (.raw ys)] => some (.custom (.scalar (Wire.value (Rust.takeN 6 0 ys))))
  | 80,[.custom (.scalar x),.custom (.scalar y)] => some (.custom (.scalar (Arithmetic.times x y)))
  | 136,[.custom (.scalar x),.custom (.scalar y)] => some (.custom (.scalar (x+y)))
  | _,_ => none

def step (sum : K) (wx : K × List Raw) : Option K := do
  let .custom (.scalar v) ← Code.evaluate (Code.plain stepPrim) Code.extensionStep 4
    [.absent,.pair (.custom (.scalar sum)) (.pair (.custom (.scalar wx.1))
      (.custom (.raw wx.2)))] | none
  return v

theorem step_eq (sum : K) (wx : K × List Raw) :
    step sum wx = some (sum + extTerm wx) := by
  change some (sum + Arithmetic.times wx.1 (Wire.value (Rust.takeN 6 0 wx.2))) = _
  rw [Arithmetic.times_eq]
  rfl

def accumulate (sum : K) (pairs : List (K × List Raw)) := pairs.foldlM step sum

theorem accumulate_eq (sum : K) (pairs : List (K × List Raw)) :
    accumulate sum pairs = some (sum + (pairs.map extTerm).sum) := by
  unfold accumulate
  induction pairs generalizing sum with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldlM_cons,step_eq,Option.bind_eq_bind,Option.bind_some,ih,
      List.map_cons,List.sum_cons,add_assoc]

abbrev Fold := K → List (K × List Raw) → Option K

def onePrim (fold : Fold) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 337,[.custom (.fields ws),.custom (.raw ys)] =>
    some (.custom (.scalar (((ws.zip ys).map baseTerm).sum)))
  | 142,[v] => some v
  | 102,[.custom (.raw ys),.word k] => some (.custom (.chunks (pieces k ys)))
  | 338,[.custom (.fields ws),.custom (.chunks cs)] => some (.custom (.zipped (ws.zip cs)))
  | 76,[] => some (.custom (.scalar 0))
  | 339,[.custom (.zipped pairs),.custom (.scalar v),.data 0 _] =>
    (fold v pairs).map fun x => .custom (.scalar x)
  | _,_ => none

def one (base : Bool) (ws : List K) (xs : List Raw) : Option K := do
  let .custom (.scalar y) ← Code.evaluate (Code.plain (onePrim accumulate)) Code.oneColumn 7
    [.pair (.flag base) (.custom (.fields ws)),.pair (.custom (.raw xs)) .empty] | none
  return y

theorem one_base (γ : Fin d → K) (v : Column (2^d)) :
    one true (weights γ) (List.ofFn v) = some (Wire.values γ baseColumn v) := by
  rw [← base_eq]
  rfl

theorem one_ext (γ : Fin d → K) (v : Column (2^d*6)) :
    one false (weights γ) (List.ofFn v) =
      some (Wire.values γ (extColumn HayateGoldSix.basis) v) := by
  rw [← ext_eq,one,show accumulate = (fun sum pairs => some (sum + (pairs.map extTerm).sum))
    from funext fun _ => funext fun _ => accumulate_eq _ _]
  change some (0 + (((weights γ).zip (pieces 6 (List.ofFn v))).map extTerm).sum) = _
  rw [zero_add]

end Columns

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
