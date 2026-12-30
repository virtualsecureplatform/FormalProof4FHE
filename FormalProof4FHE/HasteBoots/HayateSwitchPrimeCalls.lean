module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeParent

@[expose] public section
/-! Pass the updated allocation directly to each recursive call.
The second invocation receives the result returned by the first.
Its normal return supplies the parent postcondition. -/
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

def returns := child (s.args wide) (s.buffer x wide) = some (s.output wide (s.depthRow x))

def remaining := s.depthFrame (s.lower r x) wide 38
  [(if wide then 110 else 85,span (s.base+2^r) (2^r))]

def subArgs (b d a : ℕ) := (if wide then [token] else []) ++
  [span b (2^r),unit,unit,table s.tw.length (wordAt s.tw),.word d,.word a]

theorem first_call (h : s.Big r)
    (ok : (s.left r).returns (s.updated r x) wide child) :
    PathD wide child (s.divided r x wide) 1 (s.remaining r x wide) := by
  intro bank
  let p := body wide
  let vm := machine wide child
  let m := (s.divided r x wide).before vm p bank 0
  have k : vm.run p ((s.divided r x wide).start bank) 1 =
      Code.resume (if wide then 116 else 91) 38
        ((child (s.subArgs r wide s.base ((s.depth+1)%2^64) ((s.half*2)%2^64))
          (s.buffer (s.updated r x) wide)).map (fun z => (z.1,m.write p.locals.length z.2))) :=
    by cases wide <;> rfl
  obtain ⟨d,l,_⟩ := s.increments h.toValid
  change child ((s.left r).args wide)
    ((kind wide).mem (s.left r).cap (s.updated r x)) =
      some (unit,(kind wide).mem (s.left r).cap (s.lower r x)) at ok
  rw [(s.children r h).1] at ok
  rw [k,d,l,show s.subArgs r wide s.base (s.depth+1) (s.half*2) = (s.left r).args wide from rfl,
      buffer,ok]
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem second_call (h : s.Big r)
    (ok : (s.right r).returns (s.lower r x) wide child) :
    Ends wide child (s.remaining r x wide) (s.output wide (s.depthRow x)) := by
  intro bank
  let p := body wide
  let vm := machine wide child
  let m := (s.remaining r x wide).before vm p bank 0
  have k : vm.run p ((s.remaining r x wide).start bank) 1 =
      Code.resume (if wide then 126 else 100) 42
        ((child (s.subArgs r wide (s.base+2^r) ((s.depth+1)%2^64) (((s.half*2)%2^64+1)%2^64))
          (s.buffer (s.lower r x) wide)).map (fun z => (z.1,m.write p.locals.length z.2))) :=
    by cases wide <;> rfl
  obtain ⟨d,_,u⟩ := s.increments h.toValid
  unfold returns buffer output at ok
  rw [(s.children r h).2,s.join r x h] at ok
  refine ⟨1,?_⟩
  rw [k,d,u,show s.subArgs r wide (s.base+2^r) (s.depth+1) (s.half*2+1) =
      (s.right r).args wide from rfl,buffer,ok]
  cases wide <;> rfl

theorem parent (h : s.Big r)
    (a : (s.left r).returns (s.updated r x) wide child)
    (b : (s.right r).returns (s.lower r x) wide child) : s.atDepth x wide child 6 := by
  have g := s.depth_branch x wide child
  have large : 1024 < s.n :=
    Nat.pow_lt_pow_right (a := 2) (m := 10) (n := s.log) (by decide) h.large
  rw [decide_eq_false (not_le.mpr large),ite_eq_right (by decide)] at g
  exact (s.second_call r x wide child h b).after
    ((((g.trans (s.large_start r x wide child h)).trans
       (s.large_stage r x wide child h)).trans (s.split_parent r x wide child h)).trans
       (s.first_call r x wide child h a))

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
