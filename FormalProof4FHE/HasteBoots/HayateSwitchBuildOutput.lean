module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRun

@[expose] public section
/-! Observe a finite exit from a helper that returns a Rust enum
or record. A failed assertion is distinct from an ordinary None. -/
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

def maybe : V → V
  | .data 0 _ => .absent
  | .data 1 f => .present (f 0)
  | _ => .empty

def answer : ConcreteNTTWordSquareRoot.Outcome → Option V
  | .root x => some (.present (.word x))
  | .noRoot => some .absent
  | .assertionFailure => none

def project (get : V → V) : Progress Unit Unit → Option (Option V)
  | .returned v _ => some (some (get v))
  | .stopped => some none
  | _ => none

def Output (vm : VM) (p : Body) (e : Frame) (get : V → V) (v : Option V) :=
  ∀ b, ∃ n, project get (vm.run p (e.start b) n) = some v

variable {vm : VM} {p : Body} {e f : Frame} {get : V → V} {v : Option V}
    {o : Progress Unit Unit} {xs : List V} {n : ℕ}

theorem Output.use (h : Output vm p e get v) (seen : e.has o) :
    ∃ k, project get (vm.run p o k) = some v := by
  obtain ⟨b,rfl⟩ := Entry.restart seen
  exact h b

theorem Output.after (h : Output vm p f get v) (path : Path vm p e n f) :
    Output vm p e get v := by
  intro b
  obtain ⟨k,hk⟩ := h.use (path b)
  exact ⟨n+k,by rw [Machine.run_add]; exact hk⟩

theorem stopped (h : Code.invoke vm p n xs () = .stopped) : run vm p xs = none := by
  have no : ¬∃ w, vm.reaches p (.atBlock 0 (Code.args xs ())) w () := by
    rintro ⟨w,hw⟩
    rw [Machine.advance _ n] at hw
    change vm.reaches p (Code.invoke vm p n xs ()) w () at hw
    rw [h] at hw
    obtain ⟨k,hk⟩ := hw
    have eq : vm.run p .stopped k = .stopped := by
      clear hk
      induction k with
      | zero => rfl
      | succ k ih => rw [Machine.run,ih]; rfl
    rw [eq] at hk
    contradiction
  rw [run,dite_eq_right no]

theorem project_eq (h : project get (Code.invoke vm p n xs ()) = some v) :
    (run vm p xs).map get = v := by
  cases eq : Code.invoke vm p n xs () with
  | atBlock => rw [eq] at h; contradiction
  | stopped =>
    rw [eq] at h
    rw [stopped eq]
    exact Option.some.inj h
  | returned r u =>
    rw [eq] at h
    rw [run_eq (vm := vm) (p := p) (xs := xs) (v := r) ⟨n,eq⟩]
    exact Option.some.inj h

theorem Output.start (h : Output vm p e get v) (seen : e.has (Code.invoke vm p n xs ())) :
    (run vm p xs).map get = v := by
  obtain ⟨k,hk⟩ := h.use seen
  apply project_eq (n := n+k)
  rw [Code.invoke_add]
  exact hk

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
