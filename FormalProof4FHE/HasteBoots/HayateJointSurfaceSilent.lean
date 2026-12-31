module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceErasure

@[expose] public section
/-! Erasing observations commutes with the recursive dispatcher for the same two execution limits and physical arguments. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Erasure

variable {S T X : Type} {f : T → S} {h : Handler S} {g : Handler T}
    {lib : Imports S} {aux : Imports T} {depth fuel i j : ℕ} {x : T} {y : S}
    {mem : Heap} {xs : List Datum} {ans : Reply} {exit : End} {inv : Invocation}
    {req : Request} {pc : Option Nat} {raw : BasicBlock} {dispose : Dispose}

def Related (f : T → S) (g : Child T) (h : Child S) :=
  ∀ i x mem xs, forget f (g i x mem xs) = h i (f x) mem xs

namespace Silent
variable (ok : Silent f aux lib)
include ok

theorem route {first : Child T} {second : Child S} (link : Related f first second) :
    Compatible f (dispatch aux first) (dispatch lib second) := by
  intro i j x mem req
  unfold dispatch
  cases implementation i j req.func with
  | some k => exact link k x mem req.values
  | none =>
    cases Results.lookup req.invocation.func with
    | none => exact ok.foreign i j x mem req
    | some p =>
      obtain ⟨id,op⟩ := p
      simp only [ok.payload]
      cases Results.evaluate lib.payload id op mem req.values <;> rfl

theorem recursive (fuel depth : ℕ) :
    Related f (children aux fuel depth) (children lib fuel depth) := by
  induction depth with
  | zero => exact fun _ _ _ _ => rfl
  | succ d ih =>
    intro i x mem xs
    simp only [children,ok.cleanup]
    split
    · rw [←(ok.route ih).loop i fuel (some 0) (enter i mem xs) x]
      cases run (dispatch aux (children aux fuel d)) lib.cleanup i fuel
        (some 0) (enter i mem xs) x with
      | none => rfl
      | some pair =>
        obtain ⟨post,z⟩ := pair
        simp only [Option.bind_eq_bind,Option.bind_some,forget,Option.map_some,dropState]
        cases reply i mem xs post <;> rfl
    rfl

theorem success :
    children lib fuel depth i (f x) mem xs = some (ans,y) ↔
      ∃ z, children aux fuel depth i x mem xs = some (ans,z) ∧ f z = y := by
  rw [←ok.recursive fuel depth i x mem xs,forget,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨out,z⟩,hit,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨z,hit,rfl⟩
  rintro ⟨z,hit,rfl⟩
  exact ⟨_,hit,rfl⟩

theorem failed :
    children aux fuel depth i x mem xs = none ↔
      children lib fuel depth i (f x) mem xs = none := by
  rw [←ok.recursive fuel depth i x mem xs,forget,Option.map_eq_none_iff]

end Silent

end Erasure

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
