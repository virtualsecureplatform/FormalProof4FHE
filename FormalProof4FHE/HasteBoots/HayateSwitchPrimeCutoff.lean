module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeEntry

@[expose] public section
/-! Trace the 1024-word threshold on both kernels. At or below
it the source enters the breadth-first body with the same twiddles,
depth, half and mutable allocation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

variable (wide : Bool)
variable (child : Effect)

def depthRow := s.write x (depthFirst s.log s.depth s.half s.tw (s.data x))

def depthFrame (pc : ℕ) (more : Live Data := []) : Frame :=
  let v := span s.base s.n
  let tw := table s.tw.length (wordAt s.tw)
  let args : Live Data := if wide then
    [(2,token),(3,v),(4,unit),(6,tw),(9,.word s.n),(7,.word s.depth),(8,.word s.half)]
  else [(1,v),(2,unit),(3,unit),(4,tw),(7,.word s.n),(5,.word s.depth),(6,.word s.half)]
  ⟨pc,more ++ ((body wide).locals.length,s.buffer x wide)::args,()⟩

abbrev PathD := Path (machine wide child) (body wide)
abbrev Ends := DoneAt (machine wide child) (body wide)

def atDepth (pc : ℕ) :=
  Ends wide child (s.depthFrame x wide pc) (s.output wide (s.depthRow x))

theorem depth_enter :
    (s.depthFrame x wide 6).has (Code.invoke (machine wide child) (body wide) 2
      (Code.external (body wide) (s.params wide) (s.buffer x wide)) ()) := by
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem depth_branch :
    PathD wide child (s.depthFrame x wide 6) 1
      (s.depthFrame x wide (if decide (s.n ≤ 1024) then 9 else 10)) := by
  intro bank
  let vm := machine wide child
  let p := body wide
  let m := (s.depthFrame x wide 6).before vm p bank 0
  have e : vm.run p ((s.depthFrame x wide 6).start bank) 1 =
      Progress.atBlock (if decide (s.n ≤ 1024) then 9 else 10) m := by cases wide <;> rfl
  rw [e]
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cutoff (h : s.Valid) (le : s.log ≤ 10) : s.atDepth x wide child 6 := by
  have eq : s.depthRow x = s.breadthRow s.log x := by
    unfold depthRow breadthRow
    cases e : s.log with
    | zero => rfl
    | succ n =>
      rw [depthFirst,ite_eq_left (show n+1 ≤ 10 by omega)]
  have gate := s.depth_branch x wide child
  have small : s.n ≤ 1024 :=
    Nat.pow_le_pow_right (n := 2) (i := s.log) (j := 10) (by decide) le
  rw [decide_eq_true small,ite_eq_left rfl] at gate
  apply DoneAt.after _ gate
  intro bank
  let vm := machine wide child
  let p := body wide
  let m := (s.depthFrame x wide 9).before vm p bank 0
  have k : vm.run p ((s.depthFrame x wide 9).start bank) 1 =
      Code.resume (if wide then 16 else 14) 12
        ((bottom wide (s.args wide) (s.buffer x wide)).map
          (fun r => (r.1,m.write p.locals.length r.2))) := by cases wide <;> rfl
  refine ⟨1,?_⟩
  rw [k,s.bottom_eq x wide h,eq]
  cases wide <;> rfl

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
