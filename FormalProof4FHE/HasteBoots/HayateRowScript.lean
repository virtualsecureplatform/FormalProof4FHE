module
public import FormalProof4FHE.HasteBoots.HayateLoop
public import FormalProof4FHE.HasteBoots.HayateRowTests

@[expose] public section
/-!
# A scalar per row followed by both DEEP coefficients

The row loop and the two finishing draws are all charged at the
smaller rate. The two out-of-domain challenges use the joint list.
-/
namespace FormalProof4FHE.HasteBoots.HayateRowScript

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateQuantumFold (scalar)
open HayateBundles HayateChecks HayateRowTests HayateScript
open HayateLoop (Tests loop)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def bill (r : ℕ) : List Bool := List.replicate r false ++ [false,false]

structure Coins (r : ℕ) where
  raw : Fin r → Tape
  g : Tape
  h : Tape

variable {n d r : ℕ} (a : Code n d) (ys : Matrix n r)

def point (small : d ≤ 18) : Script Tape [false] :=
  .small (a.collision ys) (by
    have h := a.collisions ys
    have le := Nat.mul_le_mul_right (((2:ℕ)^35)^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    omega)

variable (e : Gaps r) (size : n ≤ 2^21)

def tests : Tests r := fun i raw =>
  HayateLoop.scalar _ ((count a ys e (scalar ∘ raw) size i).trans (by decide))

theorem prior : HayateLoop.causal (tests a ys e size) := by
  intro i x y agree
  apply congrArg draw
  exact risk_prefix _ _ _ _ _ _ (fun j hj => congrArg scalar (agree j hj))

def program : Script (Coins r) (bill r) :=
  (loop r (tests a ys e size)).bind fun xs =>
    let t := scalar ∘ xs
    (Script.small _ ((first_count a ys e t).trans (by decide))).bind fun g =>
      (Script.small _ ((second_count a ys e t (scalar g)).trans (by decide))).map fun h =>
        ⟨xs,g,h⟩

theorem recorded {log : Log} {v : Coins r}
    (run : Runs log (program a ys e size) v) : checks a ys e log v.raw v.g v.h := by
  unfold program at run
  obtain ⟨xs,hxs,more⟩ := Runs.bind run
  obtain ⟨g,hg,more⟩ := Runs.bind more
  obtain ⟨h,hh,rfl⟩ := Runs.map more
  exact ⟨HayateLoop.recorded _ (prior a ys e size) hxs,Runs.small hg,Runs.small hh⟩

end
end FormalProof4FHE.HasteBoots.HayateRowScript
