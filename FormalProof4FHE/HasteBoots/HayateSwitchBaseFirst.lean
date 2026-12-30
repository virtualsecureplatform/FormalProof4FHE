module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseCarry
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBaseStep
public import FormalProof4FHE.HasteBoots.HayateSwitchDotStep

@[expose] public section
/-! Frames for dot_step_160. Each product uses a checked row index,
a checked coefficient index and a separate checked scalar index. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace BaseDot
open Source.Code (Entry Path Total)

abbrev stepBody := Code.baseStep
def stepCall (id : ℕ) (xs : List V) : Option V := if id = 572 then add xs else none
abbrev stepVM := Code.plain stepCall
def step (xs : List V) := Code.evaluate stepVM stepBody (0+19) xs

structure Task where
  n : ℕ
  m : ℕ
  a : Dot.Rows
  x : ℕ → GoldWord

namespace Task
variable (t : Task)

def len := min t.n t.m
def weights : V := Dot.list t.n t.a
def scalars : V := .vector t.m fun i => gold (t.x i).val

def indexed (i d : ℕ) : V :=
  Bank.view (fun _ => .empty)
    (fun | 0 => if i < t.n then row (t.a i) else Cell.empty | _ => .word d)
    (.index (.slot 0 0) (.copy 1 0) 0)

theorem read_weight (i : ℕ) (d : Fin 6) (h : i < t.n) :
    t.indexed i d.val = gold (t.a i d).val := by
  rw [indexed,ite_eq_left h]
  change (if d.val < 6 then (if h : d.val < 6 then gold (t.a i ⟨d.val,h⟩).val else Cell.empty) else .empty) = _
  simp only [ite_eq_left d.isLt,dite_eq_left d.isLt]

variable (i : ℕ) (d : Fin 6) (wide : Bool) (s : Chains)

def args := [t.weights,t.scalars,.word i,.word d.val,.flag wide,pack s]
def live : Live Unit :=
  [(1,t.weights),(2,t.scalars),(3,.word i),(4,.word d.val),(5,.flag wide),(6,pack s)]

def start : Entry Unit Unit := ⟨0,t.live i d wide s,()⟩
def first (a : Acc) := push a (t.a i d) (t.x i)

def picked : Entry Unit Unit :=
  ⟨2,(8,tuple s.1)::(10,.word i)::t.live i d wide s,()⟩
def column : Entry Unit Unit :=
  ⟨4,(13,.word d.val)::(t.picked i d wide s).live,()⟩
def loaded : Entry Unit Unit :=
  ⟨6,(8,tuple s.1)::(9,gold (t.a i d).val)::(16,.word i)::t.live i d wide s,()⟩
def added : Entry Unit Unit :=
  ⟨8,(7,tuple (t.first i d s.1))::t.live i d wide s,()⟩

theorem enter : (t.start i d wide s).has (Code.invoke stepVM stepBody 0 (t.args i d wide s) ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem pick (ha : i < t.n) :
    Path stepVM stepBody (t.start i d wide s) 1 (t.picked i d wide s) := by
  intro b
  let m := (t.start i d wide s).before stepVM stepBody b 0
  change Entry.has _ (Dot.guard m (i < t.n) 2)
  rw [Dot.guard_ok m ha]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem select :
    Path stepVM stepBody (t.picked i d wide s) 1 (t.column i d wide s) := by
  intro b
  let m := (t.picked i d wide s).before stepVM stepBody b 0
  change Entry.has _ (Dot.guard m (d.val < 6) 4)
  rw [Dot.guard_ok m d.isLt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem load (ha : i < t.n) (hx : i < t.m) :
    Path stepVM stepBody (t.column i d wide s) 1 (t.loaded i d wide s) := by
  intro b
  let m := (t.column i d wide s).before stepVM stepBody b 0
  change Entry.has _ (Dot.guard m (i < t.m) 6)
  rw [Dot.guard_ok m hx]
  exact ⟨rfl,rfl,rfl,t.read_weight i d ha,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem update (hx : i < t.m) :
    Path stepVM stepBody (t.loaded i d wide s) 1 (t.added i d wide s) := by
  intro b
  let m := (t.loaded i d wide s).before stepVM stepBody b 0
  change Entry.has _ (Code.resume 7 8
    ((add [tuple s.1,gold (t.a i d).val,
      if i < t.m then gold (t.x i).val else .empty]).map (·,m)))
  rw [ite_eq_left hx,add_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem common (lt : i < t.len) :
    Path stepVM stepBody (t.start i d wide s) 4 (t.added i d wide s) := by
  obtain ⟨ha,hx⟩ := lt_min_iff.mp lt
  exact (((t.pick i d wide s ha).trans (t.select i d wide s)).trans
    (t.load i d wide s ha hx)).trans (t.update i d wide s hx)

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
