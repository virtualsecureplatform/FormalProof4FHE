module
public import FormalProof4FHE.TFHE.PBSParityCapacity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Forward
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
open Merge (Frame)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (os : List Op) (o : Op) (W : SwitchMasks)
local notation "v₀" => logic v os
local notation "g₀" => Hybrid.run t k f os W

/-- The final file determines all switch requests, in the order
used by the evaluator. It does not include the switch responses. -/
def requests : List Op → Registers → List Cipher
  | [], _ => []
  | a::ps, g => let prev := fun i => g (i+1)
                Hybrid.query prev a :: requests ps prev

def free (ps : List Op) (g : Registers) :=
  History.independent (requests ps g)

def eligible (ps : List Op) (a : Op) (g : Registers) :=
  Free ⟨requests ps g,Hybrid.query g a⟩

theorem history :
    requests os g₀ = prior (secret k.1) t f (k.2.1,W,k.2.2) os := by
  induction os with
  | nil => rfl
  | cons a ps ih =>
    rw [Hybrid.run_cons,requests,prior]
    exact congrArg (List.cons _) ih

theorem enabled (g : Registers) (h : eligible os o g) : active (Hybrid.query g o) := by
  obtain ⟨a,_,he⟩ := h
  change coeff (Hybrid.query g o) a = 1 at he
  by_contra hh
  have hz : ∀ i j, digit i j (Hybrid.query g o) = 0 := fun i j => not_ne_iff.mp fun hv => hh ⟨i,j,hv⟩
  unfold digit at hz
  simp [coeff,hz,digitSign] at he

theorem next_free (g : Registers) (V : SwitchMasks) :
    free (o::os) (Hybrid.step t k g o V) ↔ eligible os o g ∧ free os g := by
  rw [free,requests,History.independent]
  rfl

def moveTable (u : Vector) := Fiber.tablePerm (secret k.1) t f os o k.2.1 k.2.2 u

theorem lock (u : Vector) : Hybrid.run t k f os (moveTable t k f os o u W) = g₀ := by
  let w : Sample := (k.2.1,W,k.2.2)
  let a := direction (plan (secret k.1) t f w os o)
  exact funext (wires_fixed (secret k.1) t f w os a u (direction_exists (plan (secret k.1) t f w os o)).choose_spec.1)

theorem expose (u : Vector) (h : eligible os o g₀) :
    Hybrid.frame t k g₀ o (moveTable t k f os o u W) =
      Response.target k (Hybrid.query g₀ o) (Response.draw k (Hybrid.query g₀ o) W + u) := by
  have hp : pivot (secret k.1) t f (k.2.1,W,k.2.2) os o := by
    rw [eligible,history] at h
    exact h
  have ha := enabled os o g₀ h
  rw [Hybrid.frame,←Response.target_eq t k _ ha]
  apply congrArg (Response.target k _)
  have he := seen_move (secret k.1) t f os o (k.2.1,W,k.2.2) u hp
  have hc := congrArg Record.current (plan_fixed (secret k.1) t f (k.2.1,W,k.2.2) os o u)
  change request _ _ _ _ _ _ = request _ _ _ _ _ _ at hc
  rw [Fiber.seen,Fiber.turn,hc] at he
  exact he

theorem resample (h : eligible os o g₀) (p : Frame → ℝ) :
    (𝔼 u, p (Hybrid.frame t k g₀ o (moveTable t k f os o u W))) =
      𝔼 V, p (Hybrid.frame t k g₀ o V) := by
  have he := Response.integrate t k (Hybrid.query g₀ o) (enabled os o _ h) (fun y _ => p y)
  simp only [Fintype.expect_const] at he
  simp only [Hybrid.frame]
  rw [he]
  exact Fintype.expect_equiv (Equiv.addLeft (Response.draw k (Hybrid.query g₀ o) W)) _ _
    fun u => congrArg p (expose t k f os o W u h)

/-- On any event observable from previous outputs that ensures a unit
pivot, averaging the next frame against the entire retained state is
exact. All error rows and the ring table are held fixed. -/
theorem exchange (A : Registers → Prop) (h : ∀ g, A g → eligible os o g)
    (p : Registers → Frame → ℝ) :
    (𝔼 V, let g := Hybrid.run t k f os V
          flag (A g) * p g (Hybrid.frame t k g o V)) =
    (𝔼 V, let g := Hybrid.run t k f os V
          flag (A g) * (𝔼 U, p g (Hybrid.frame t k g o U))) := by
  rw [average_shift (moveTable t k f os o)]
  apply Finset.expect_congr rfl
  intro V _
  simp only [lock,← Finset.mul_expect]
  by_cases hv : A (Hybrid.run t k f os V)
  · rw [resample t k f os o V (h _ hv)]
  rw [flag_false hv,zero_mul,zero_mul]
end Circuit.Forward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
