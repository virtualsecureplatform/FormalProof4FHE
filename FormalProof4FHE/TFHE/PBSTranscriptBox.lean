module
public import FormalProof4FHE.TFHE.PBSTranscriptBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transcript
open Double Triple.Dormant
variable {n : ℕ} {X Y D C : Type} [Inhabited Y]
variable (R : Log n Y → Fin n → D) (observe : D → X → Y)
variable {K : Type} (reply : Fin n → D → K → X)

def shared (k : K) : Log n Y :=
  play (fun y i => observe (R y i) (reply i (R y i) k))

def box (y : Log n Y) (x : Fin n → X) :=
  ∀ i, observe (R y i) (x i) = y i

theorem shared_iff (h : Prior R) (k : K) (y : Log n Y) :
    shared R observe reply k = y ↔ box R observe y (fun i => reply i (R y i) k) :=
  unique _ (respond R h fun i d => observe d (reply i d k)) y

theorem possible (h : Prior R) (k : K) :
    ∃ x, shared R observe reply k = fresh R observe x := by
  let y := shared R observe reply k
  refine ⟨fun i => reply i (R y i) k,Eq.symm ?_⟩
  exact (fresh_iff R observe h _ y).mpr ((shared_iff R observe reply h k y).mp rfl)

theorem charge [Fintype X] [Nonempty X] [Fintype C] [DecidableEq Y] [Fintype K]
    (h : Prior R) (tag : D → X → C)
    (ht : ∀ d x y, tag d x = tag d y → observe d x = observe d y)
    (P : Log n Y → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ y, P y → (𝔼 x, flag (box R observe y x)) ≤
      (𝔼 k, flag (box R observe y (fun i => reply i (R y i) k))) + δ) :
    (𝔼 x, flag (P (fresh R observe x))) ≤
      (𝔼 k, flag (P (shared R observe reply k))) + ((Fintype.card C:ℝ) ^ n) * δ := by
  have hh := histories R observe tag h ht
  rw [←Nat.cast_pow]
  refine compare _ _ P hh (possible R observe reply h) hδ ?_
  intro y hy
  simpa only [fresh_iff _ _ h,shared_iff _ _ _ h,box] using hp y hy
end Circuit.Transcript
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
