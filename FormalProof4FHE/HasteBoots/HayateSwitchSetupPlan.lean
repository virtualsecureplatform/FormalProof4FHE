module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupNext
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupOrder
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainCall

@[expose] public section
/-! Build a projected plan with the extracted width checks, wrapper calls and exact weight prefix. -/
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
variable (a : Setup)
open Parameters (limb)

def planAt (i : Fin 6) : PlanData :=
  ⟨(stage i).K,(stage i).N,liveRoots i,(stage i).w,stageWords a i⟩

def projected (w : ℕ) : V := .present (.word w)

def view (p : PlanData) : V :=
  .data 0 fun j =>
    ([.word p.k,.word p.n,base p.root,projected p.width,fields p.weights] : List V)[j]?.getD .empty

def readPlan (v : V) : Option PlanData := do
  let .word k := v.field 0 | none
  let .word n := v.field 1 | none
  let .custom (.base root) := v.field 2 | none
  let .data 1 get := v.field 3 | none
  let .word width := get 0 | none
  let .custom (.fields weights) := v.field 4 | none
  some ⟨k,n,root,width,weights⟩

theorem read_view (p : PlanData) : readPlan (view p) = some p := rfl

/-- Retain exactly field 6 of the successful WHIR result. -/
def params (num rate : ℕ) : Option V :=
  (Domains.build num rate).map fun root =>
    ok (.data 0 fun j => if j = 6 then base root else .empty)

abbrev Constructor := ℕ → ℕ → Option V

def planCall (make : Constructor) : ℕ → List V → Option V
  | 101,[.word k] => some (.flag (decide (k = 2^k.log2)))
  | 102,[.word k] => if k = 0 then none else some (.word k.log2)
  | 103,[.word bits,.word rate,.word 1] => make bits rate
  | 104,[.data 0 f] => some (f 0)
  | 105,[r,.word w] => do
    let lo ← number (r.field 0)
    let hi ← number (r.field 1)
    some (.flag (decide (lo ≤ w ∧ w < hi)))
  | 106,[v] => some v
  | 107,[v,.word n] => some (.pair v (.word n))
  | _,_ => none

def planVMWith (make : Constructor) : Machine Data SourceWords :=
  ⟨globals,fun id args m =>
    match id,args with
    | 108,[v] => do
      let .ptr p := v.field 0 | none
      let .word n := v.field 1 | none
      guard (p = sourceSlot)
      let (ws,s) ← collect n m.state
      some (fields ws,{m with state := s})
    | _,_ => (planCall make id args).map (·,m)⟩

def planVM := planVMWith params

def planArgs (k rate width : ℕ) : List V :=
  [.word k,.word rate,projected width,sourcePtr]

def plan (k rate width : ℕ) (xs : SourceWords) : Option (PlanData × SourceWords) := do
  let (v,s) ← Code.eval planVM Code.fromWeights 15 (planArgs k rate width) xs
  pure (← readPlan v,s)

def taking (i : Fin 6) (xs : SourceWords) : Entry :=
  ⟨28,[(53,.word (stage i).K),(54,.word (stage i).N),(55,base (liveRoots i)),
    (56,projected (stage i).w),(58,.pair sourcePtr (.word (Parameters.count i)))],xs⟩

def withRoot (i : Fin 6) (xs : SourceWords) : Entry :=
  ⟨11,[(1,.word (stage i).K),(2,.word (stage i).rate),(3,projected (stage i).w),
    (4,sourcePtr),(10,ok (.data 0 fun j => if j = 6 then base (liveRoots i) else .empty))],xs⟩

theorem before_plan (i : Fin 6) (xs : SourceWords) (make : Constructor)
    (h : make (stage i).K.log2 (stage i).rate =
      some (ok (.data 0 fun j => if j = 6 then base (liveRoots i) else .empty))) :
    (withRoot i xs).has (Code.invoke (planVMWith make) Code.fromWeights 5
      (planArgs (stage i).K (stage i).rate (stage i).w) xs) := by
  let vm := planVMWith make
  let vs := planArgs (stage i).K (stage i).rate (stage i).w
  let m := Code.before vm Code.fromWeights 4 vs xs
  have step : Code.invoke vm Code.fromWeights 5 vs xs =
      Code.resume 10 11 ((make (stage i).K.log2 (stage i).rate).map (·,m)) := by
    fin_cases i <;> rfl
  rw [step,h]
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem after_plan (i : Fin 6) (xs : SourceWords) (make : Constructor) :
    Code.Path (planVMWith make) Code.fromWeights (withRoot i xs) 7 (taking i xs) := by
  fin_cases i <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem to_collect (i : Fin 6) (xs : SourceWords) :
    (taking i xs).has (Code.invoke planVM Code.fromWeights 12
      (planArgs (stage i).K (stage i).rate (stage i).w) xs) := by
  have h := before_plan i xs params (by rw [params,Domains.build_eq]; rfl)
  obtain ⟨b,step⟩ := Code.Entry.restart h
  rw [planVM,Code.invoke_add _ _ 5 7,step]
  exact after_plan i xs params b

theorem plan_eq (i : Fin 6) (rest : SourceWords) :
    plan (stage i).K (stage i).rate (stage i).w
      ((stageWords a i).map limb ++ rest) = some (planAt a i,rest) := by
  let xs := (stageWords a i).map limb ++ rest
  obtain ⟨b,h⟩ := Code.Entry.restart (to_collect i xs)
  let m := (taking i xs).before planVM Code.fromWeights b 0
  have step : planVM.run Code.fromWeights ((taking i xs).start b) 1 =
      Code.resume 57 32 (show Option (V × State) from do
        let (ws,s) ← collect (Parameters.count i) xs
        some (fields ws,{m with state := s})) := rfl
  have run : planVM.run Code.fromWeights ((taking i xs).start b) (1+2) =
      planVM.run Code.fromWeights
        (Code.resume 57 32 (some (fields (stageWords a i),{m with state := rest}))) 2 := by
    rw [Machine.run_add,step,← stage_length a i,show collect (stageWords a i).length xs = _ from collect_eq (stageWords a i) rest]
    rfl
  rw [plan,Code.eval,Code.invoke_add _ _ 12 3,h,run]
  rfl

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
