module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Pooled

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalDomain

open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt)
open WhirDynamicGame (Realization)
open WhirConcreteV13Encoding (slot salt)
open WhirDynamicSecurity (experiment realize)
open WhirMultiDomains (tag key tapes)
open WhirMultiInteraction (view)
open WhirHonestAdaptivePlan (value cost)
open scoped Classical
noncomputable section

abbrev Raw (n : ℕ) := (Fin n → Salt) × World

structure Address (n : ℕ) where
  i : Fin n
  s : Salt
  online : Bool
  msg : Input

variable {n : ℕ} (fit : n ≤ 2^64)

def frame (a : Address n) : Input :=
  1 :: (List.ofFn (slot fit a.i) ++ (List.ofFn (salt a.s) ++ (tag a.online :: a.msg)))

theorem unique : Function.Injective (frame fit) := by
  rintro ⟨i,s,b,x⟩ ⟨j,r,c,y⟩ h
  obtain ⟨rfl,e⟩ := WhirDynamicDomains.unique (slot fit) i j _ _ (List.cons.inj h).2
  obtain ⟨rfl,f⟩ := WhirDynamicDomains.unique salt s r _ _ e
  cases b <;> cases c <;> simp [tag] at f <;> simp [f]

def route (x : Input) : Option (Address n) :=
  if h : ∃ a, frame fit a = x then some h.choose else none

theorem decoded (a : Address n) : route fit (frame fit a) = some a := by
  unfold route
  split
  next h => exact congrArg some (unique fit h.choose_spec)
  next h => exact (h ⟨a,rfl⟩).elim

theorem routed {x : Input} {a : Address n} (h : route fit x = some a) :
    frame fit a = x := by
  unfold route at h
  split at h
  next ok => rw [← Option.some.inj h]; exact ok.choose_spec
  contradiction

def input : Coordinate → Input
  | .inl (x,_) | .inr (x,_) => x

/-- A fresh tape supplies exactly the coordinates missing from each side. -/
def outside (v u : World) : World :=
  fun c => if route fit (input c) = none then u c else v c

def inside (v u : World) : World :=
  fun c => if route fit (input c) = none then v c else u c

def session (x : Raw n) := realize (slot fit) salt (x.1,(tapes x.2).2)

theorem keyTape (v u : World) : (tapes (outside fit v u)).1 = (tapes u).1 := by
  funext c
  have no : route fit (input (key (false,c))) = none := by
    unfold route
    split
    next h =>
      obtain ⟨a,h⟩ := h
      rcases c with ⟨x,i⟩|⟨x,i⟩ <;> simp [frame,key,input,tag] at h
    rfl
  exact ite_eq_left no

theorem external (v u : World) (x : Input) (off len : ℕ) (h : route fit x = none) :
    bytes (outside fit v u) x off len = bytes u x off len := by
  unfold bytes
  congr 1
  funext j
  exact ite_eq_left h

theorem internal (v u : World) (x : Input) (off len : ℕ) (a : Address n)
    (h : route fit x = some a) :
    bytes (inside fit v u) (frame fit a) off len = bytes u x off len := by
  rw [routed fit h]
  unfold bytes
  congr 1
  funext j
  exact ite_eq_right (by change route fit x ≠ none; rw [h]; simp)

theorem stream (x : Raw n) (a : Address n) (off len : ℕ) :
    bytes (view ((session fit x a.i).2 a.s) a.online) a.msg off len =
      bytes x.2 (frame fit a) off len := by
  rcases a with ⟨i,s,b,msg⟩
  cases b <;> rfl

def read (msg : Input) (off len : ℕ) : OracleProgram.Program Input :=
  .read msg off len (fun b => .pure b)

theorem readout (msg : Input) (off len : ℕ) (w : World) :
    value (read msg off len) w = bytes w msg off len ∧ cost (read msg off len) w = 1 :=
  ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalDomain
