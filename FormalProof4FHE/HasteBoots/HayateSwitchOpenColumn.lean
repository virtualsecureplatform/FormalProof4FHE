module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffCast
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseList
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

open Arithmetic.Coeff (Ops)

def stepPrim (op : Ops) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 439,[.custom (.raw ys)] =>
    (Arithmetic.Coeff.readSlice ys).map fun y => .custom (.scalar y)
  | 80,[.custom (.scalar x),.custom (.scalar y)] => some (.custom (.scalar (op.mul x y)))
  | 136,[.custom (.scalar x),.custom (.scalar y)] => some (.custom (.scalar (op.add x y)))
  | _,_ => none

def unpack (v : Option V) : Option K := do
  let .custom (.scalar y) ← v | none
  return y

def stepArgs (sum : K) (wx : K × List Raw) : List V :=
  [.absent,.pair (.custom (.scalar sum)) (.pair (.custom (.scalar wx.1))
    (.custom (.raw wx.2)))]

def step (sum : K) (wx : K × List Raw) : Option K :=
  unpack (Code.evaluate (Code.plain (stepPrim Arithmetic.Coeff.source)) Code.extensionStep 4
    (stepArgs sum wx))

theorem step_eq (sum : K) (wx : K × List Raw) (len : wx.2.length = 6) :
    step sum wx = some (sum + extTerm wx) := by
  let vm := Code.plain (stepPrim Arithmetic.Coeff.spec)
  let m := Code.before vm Code.extensionStep 0 (stepArgs sum wx) ()
  have h : Code.invoke vm Code.extensionStep 1 (stepArgs sum wx) () =
      Code.resume 10 2 (((Arithmetic.Coeff.readSlice wx.2).map
        fun y => (Cell.custom (.scalar y) : V)).map (·,m)) := by rfl
  rw [Arithmetic.Coeff.read_ok wx.2 len] at h
  rw [step,Arithmetic.Coeff.source_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 3,h]
  rfl

def accumulate (sum : K) (pairs : List (K × List Raw)) := pairs.foldlM step sum

theorem accumulate_eq (sum : K) (pairs : List (K × List Raw))
    (len : ∀ p ∈ pairs, p.2.length = 6) :
    accumulate sum pairs = some (sum + (pairs.map extTerm).sum) := by
  unfold accumulate
  induction pairs generalizing sum with
  | nil => simp
  | cons p ps ih =>
    have head := len p List.mem_cons_self
    have tail := ih (len := fun q h => len q (List.mem_cons_of_mem _ h))
    simp only [List.foldlM_cons,step_eq _ p head,Option.bind_eq_bind,Option.bind_some,tail,
      List.map_cons,List.sum_cons,add_assoc]

theorem zipped_width (ws : List K) (xs : List Raw) :
    ∀ p ∈ ws.zip (pieces 6 xs), p.2.length = 6 := by
  intro p h
  have mem := List.of_mem_zip h
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp mem.2
  rw [← hj,List.length_ofFn]

abbrev Fold := K → List (K × List Raw) → Option K

def onePrim (zero : K) (fold : Fold) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 337,[.custom (.fields ws),.custom (.raw ys)] =>
    (Arithmetic.BaseDot.compute ws ys).map fun x => .custom (.scalar x)
  | 142,[v] => some v
  | 102,[.custom (.raw ys),.word k] => some (.custom (.chunks (pieces k ys)))
  | 338,[.custom (.fields ws),.custom (.chunks cs)] => some (.custom (.zipped (ws.zip cs)))
  | 76,[] => some (.custom (.scalar zero))
  | 339,[.custom (.zipped pairs),.custom (.scalar v),.data 0 _] =>
    (fold v pairs).map fun x => .custom (.scalar x)
  | _,_ => none

def oneArgs (base : Bool) (ws : List K) (xs : List Raw) : List V :=
  [.pair (.flag base) (.custom (.fields ws)),.pair (.custom (.raw xs)) .empty]

def one (base : Bool) (ws : List K) (xs : List Raw) : Option K :=
  unpack (Code.evaluate (Code.plain (onePrim Arithmetic.Coeff.source.zero accumulate))
    Code.oneColumn 7 (oneArgs base ws xs))

attribute [local irreducible] accumulate Arithmetic.BaseDot.compute

theorem one_base (γ : Fin d → K) (v : Column (2^d)) :
    one true (weights γ) (List.ofFn v) = some (Wire.values γ baseColumn v) := by
  let vm := Code.plain (onePrim Arithmetic.Coeff.source.zero accumulate)
  let args := oneArgs true (weights γ) (List.ofFn v)
  let m := Code.before vm Code.oneColumn 1 args ()
  have h : Code.invoke vm Code.oneColumn 2 args () = Code.resume 0 4
      (((Arithmetic.BaseDot.compute (weights γ) (List.ofFn v)).map
        fun y => (Cell.custom (.scalar y) : V)).map (·,m)) := by
    rfl
  rw [Arithmetic.BaseDot.compute_eq,base_eq] at h
  rw [one,Code.evaluate,Code.eval,Code.invoke_add _ _ 2 5,h]
  rfl

theorem one_ext (γ : Fin d → K) (v : Column (2^d*6)) :
    one false (weights γ) (List.ofFn v) =
      some (Wire.values γ (extColumn HayateGoldSix.basis) v) := by
  let vm := Code.plain (onePrim Arithmetic.Coeff.spec.zero accumulate)
  let args := oneArgs false (weights γ) (List.ofFn v)
  let m := Code.before vm Code.oneColumn 5 args ()
  have h : Code.invoke vm Code.oneColumn 6 args () = Code.resume 0 14
      (((accumulate 0 ((weights γ).zip (pieces 6 (List.ofFn v)))).map
        fun y => (Cell.custom (.scalar y) : V)).map (·,m)) := by rfl
  rw [accumulate_eq _ _ (zipped_width _ _),zero_add,ext_eq] at h
  rw [one,Arithmetic.Coeff.source_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 6 1,h]
  rfl

end Columns

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
