module
public import FormalProof4FHE.TFHE.PBSForwardMotion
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

def clear (g : Registers) :=
  ¬∃ i < os.length, ¬Hybrid.right d k v₀ g i

def live (g : Registers) := clear d k v os g ∧ free os g
def ready (g : Registers) := live d k v os g ∧ eligible os o g

theorem after :
    live d k v (o::os) (Hybrid.run t k f (o::os) W) ↔
      ready d k v os o g₀ ∧ Hybrid.keep t d k v₀ g₀ o W := by
  have he : clear d k v (o::os) (Hybrid.run t k f (o::os) W) ↔
      clear d k v os g₀ ∧
      Hybrid.right d k (Hybrid.update v₀ o) (Hybrid.step t k g₀ o W) 0 := by
    change ¬Hybrid.fails t d k v f (o::os) W ↔ ¬Hybrid.fails t d k v f os W ∧ _
    rw [Stopped.cons,not_or,not_not]
  rw [live,he,Hybrid.run_cons,next_free]
  exact ⟨fun h => ⟨⟨⟨h.1.1,h.2.2⟩,h.2.1⟩,enabled _ _ _ h.2.1,h.1.2⟩,
    fun h => ⟨⟨h.1.1.1,h.2.2⟩,h.1.2,h.1.1.2⟩⟩

def retained (p : Registers → ℝ) :=
  𝔼 V, let g := Hybrid.run t k f os V
       flag (live d k v os g) * p g

theorem update (p : Registers → ℝ) :
    retained t d k v f (o::os) p =
      retained t d k v f os (fun g =>
        flag (eligible os o g) * Hybrid.advance t d k v₀ g o p) := by
  have he := exchange t k f os o (ready d k v os o) (fun _ h => h.2)
    (fun g y => flag (Hybrid.accepts t d k v₀ g o y) * p (Hybrid.next t k g y))
  refine Eq.trans ?_ (he.trans ?_)
  · apply Finset.expect_congr rfl
    intro V _
    simp only [after,Stopped.both,mul_assoc]
    rw [Hybrid.run_cons]
    rfl
  apply Finset.expect_congr rfl
  intro V _
  simp only [ready,Stopped.both,mul_assoc]
  rfl

/-- Equality for all real tests of all registers. The restriction
to a movable history is computed separately on both sides. -/
theorem equal (p : Registers → ℝ) :
    retained t d k v f os p =
      Hybrid.weight t d k v f os (fun g => flag (free os g) * p g) := by
  induction os generalizing p with
  | nil =>
    have he : live d k v [] f := ⟨by simp [clear],trivial⟩
    change (𝔼 _ : SwitchMasks, flag (live d k v [] f) * p f) = flag (free [] f) * p f
    rw [Fintype.expect_const,flag_true he,flag_true he.2]
  | cons a ps ih =>
    rw [update,ih,Hybrid.weight]
    apply congrArg (Hybrid.weight t d k v f ps)
    funext g
    simp only [Hybrid.advance,Finset.mul_expect,next_free,Stopped.both]
    exact Finset.expect_congr rfl fun _ _ => by ring

theorem dominate (p : Registers → ℝ) (hp : ∀ g, 0 ≤ p g) :
    retained t d k v f os p ≤ Hybrid.weight t d k v f os p := by
  rw [equal]
  refine Hybrid.monotone t d k v f os fun g => ?_
  exact mul_le_of_le_one_left (hp g)
    ((monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial))
end Circuit.Forward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
