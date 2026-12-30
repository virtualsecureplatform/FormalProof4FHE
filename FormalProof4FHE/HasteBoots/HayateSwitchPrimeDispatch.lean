module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePlan

@[expose] public section
/-! Check the plan length assertion and both modulus cutovers
before reaching the Goldilocks equality test. The extracted feature
probe then selects its matching implementation. -/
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

namespace Plan
variable (s : Node) (x : Row) (wide : Bool)

def active (pc : ℕ) : Frame :=
  ⟨pc,[(1,desc s),(2,span s.base s.n),(Code.fwdPlan.locals.length,s.buffer x wide)],()⟩

theorem compare (len : s.tw.length = s.n) :
    (active s x wide 5).has (Code.invoke (vm wide) Code.fwdPlan 3
      (Code.external Code.fwdPlan (args s) (s.buffer x wide)) ()) := by
  let xs := Code.external Code.fwdPlan (args s) (s.buffer x wide)
  let m := Code.before (vm wide) Code.fwdPlan 2 xs ()
  have e : Code.invoke (vm wide) Code.fwdPlan 3 xs () =
      Progress.atBlock (if decide (s.n = s.tw.length) then 5 else 6) m := rfl
  rw [e,decide_eq_true len.symm]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem solinas : Path (vm wide) Code.fwdPlan (active s x wide 5) 3 (active s x wide 17) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def chosen : Frame :=
  ⟨if wide then 50 else 52,(Code.fwdPlan.locals.length,s.buffer x wide)::
    (if wide then [(87,token),(88,span s.base s.n),(89,unit),(90,unit),
      (92,table s.tw.length (wordAt s.tw))]
     else [(96,span s.base s.n),(97,unit),(98,unit),(100,table s.tw.length (wordAt s.tw))]),()⟩

theorem choose : Path (vm wide) Code.fwdPlan (active s x wide 17) 3 (chosen s x wide) := by
  intro bank
  let m := (active s x wide 17).before (vm wide) Code.fwdPlan bank 0
  have e : (vm wide).run Code.fwdPlan ((active s x wide 17).start bank) 1 =
      Code.resume 83 26 ((detect wide).map (·,m)) := rfl
  rw [show 3 = 1+2 from rfl,Machine.run_add,e,detect_eq]
  cases wide
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem call (h : s.Valid) (hd : s.depth = 0) (hh : s.half = 0) :
    DoneAt (vm wide) Code.fwdPlan (chosen s x wide)
      (s.output wide (s.depthRow x)) := by
  intro bank
  let p := Code.fwdPlan
  let m := (chosen s x wide).before (vm wide) p bank 0
  have e : (vm wide).run p ((chosen s x wide).start bank) 1 =
      Code.resume (if wide then 86 else 95) (if wide then 61 else 63)
        ((kernel wide (smallArgs s wide) (s.buffer x wide)).map
          (fun r => (r.1,m.write p.locals.length r.2))) := by cases wide <;> rfl
  refine ⟨1+(if wide then 2 else 3),?_⟩
  rw [Machine.run_add,e,kernel_eq s x wide h hd hh]
  cases wide <;> rfl

theorem run_eq (h : s.Valid) (hd : s.depth = 0) (hh : s.half = 0) :
    run wide (args s) (s.buffer x wide) = some (unit,s.buffer (s.depthRow x) wide) := by
  have len : s.tw.length = s.n := by rw [h.len,Node.cap,hd]; rfl
  exact ((call s x wide h hd hh).after ((solinas s x wide).trans
    (choose s x wide))).finish (compare s x wide len)

end Plan

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
