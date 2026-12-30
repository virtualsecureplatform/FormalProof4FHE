module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildDigit

@[expose] public section
/-! Looping callees use a finite execution witness. The final value
is uniquely determined, independently of the chosen witness. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

def run (vm : VM) (p : Body) (xs : List V) : Option V :=
  if h : ∃ v, vm.reaches p (.atBlock 0 (Code.args xs ())) v () then some h.choose else none

def Returns (vm : VM) (p : Body) (e : Frame) (v : V) : Prop :=
  ∀ b, vm.reaches p (e.start b) v ()

variable {vm : VM} {p : Body} {xs : List V} {e f : Frame} {v : V} {n : ℕ}

theorem run_eq (h : vm.reaches p (.atBlock 0 (Code.args xs ())) v ()) :
    run vm p xs = some v := by
  have ok := Exists.intro (p := fun w => vm.reaches p (.atBlock 0 (Code.args xs ())) w ()) v h
  obtain ⟨k,hk⟩ := h
  have same := ok.choose_spec
  rw [Machine.advance _ k,hk,Machine.returned_iff] at same
  rw [run,dite_eq_left ok,same.1]

theorem Returns.use (h : Returns vm p e v) {o : Progress Unit Unit} (seen : e.has o) :
    vm.reaches p o v () := by
  obtain ⟨b,rfl⟩ := Entry.restart seen
  exact h b

theorem Returns.start (h : Returns vm p e v) (seen : e.has (Code.invoke vm p n xs ())) :
    run vm p xs = some v :=
  run_eq ((Machine.advance vm n).mpr (h.use seen))

theorem Returns.after (h : Returns vm p f v) (path : Path vm p e n f) :
    Returns vm p e v := fun b => (Machine.advance vm n).mpr (h.use (path b))

theorem Returns.done (h : ∀ b, vm.run p (e.start b) n = .returned v ()) :
    Returns vm p e v := fun b => ⟨n,h b⟩

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
