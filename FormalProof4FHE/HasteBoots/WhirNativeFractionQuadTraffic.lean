module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionQuadratic
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionQuadTraffic
open WhirSharedSumcheck (State honest endpoints boolean alphaTag horner fold folds)
open WhirGoldFour (K)
open InputIndexedOracle (World Input)
open WhirNativeFractionMeter (Traffic blocks Log)
open WhirConcreteV13Profile (profile)
open WhirHonestLoop (Run join pure_run)
open WhirHonestExecute (input poly generate Result)
open WhirHonestQuadratic (program)
open WhirProofLoop (execute advance Record post challenges)
open WhirPublicRounds (values)
open WhirForkExecution (scalar)
noncomputable section

variable (w : World) (r : ℕ) {s : State K} {j : ℕ} {a : Input} {log : Log}

theorem draw {p a' : Input} {x : K} {t : ℕ}
    (size : p.length = a.length + 139)
    (run : Run w (scalar profile 9 alphaTag p) (a',x) log)
    (calls : log.length = t+3) :
    a'.length = a.length + 1479 ∧ Traffic log 1 t (a.length+1394) := by
  obtain ⟨u,h⟩ := WhirNativeFractionScalar.requests run
  have eq : t = u := by have := h.commands; omega
  subst u
  have width := WhirNativeFractionTraffic.grow run
  rw [size,show alphaTag.length = 22 by decide +kernel] at width h
  exact ⟨width,h⟩

def fixed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, len => (len+1394) + fixed n (len+1479)

def pairs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, size => size/2 + pairs n (size/2)

theorem total (h n : ℕ) : pairs h (2^h*n) + n = 2^h*n := by
  induction h with
  | zero => simp [pairs]
  | succ h ih =>
    rw [pairs,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    omega

theorem afterSize (n : ℕ) {z : K} (size : s.size = 2*n) :
    (s.next (values (poly s)) z).size = n := by
  change s.size/2 = n
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionQuadTraffic
