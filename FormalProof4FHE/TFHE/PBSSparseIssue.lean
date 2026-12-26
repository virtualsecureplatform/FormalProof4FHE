module
public import FormalProof4FHE.TFHE.PBSSparseAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

def issued (u : Fin bs.length → Vector) :=
  Logged.plan t k f bs (Logged.sample t k f bs u)

def next (u : Vector) :=
  Logged.advance t k f (ColumnLaw.observe S E (Hybrid.query f o) u)

theorem head (u : Fin (o::bs).length → Vector) :
    issued t k f (o::bs) u 0 = Hybrid.query f o := by simp [issued,Logged.plan]

theorem tail (u : Fin (o::bs).length → Vector) (j : Fin bs.length) :
    issued t k f (o::bs) u j.succ =
      issued t k (next t k f o (u 0)) bs (Fin.tail u) j := by
  change Logged.plan t k f (o::bs)
    (Logged.unfoldWith t k f (o::bs) (fun i _ => u i)) j.succ = _
  rw [Logged.sequence,Logged.plan]
  simp only [Fin.cons_succ,Fin.tail_cons,Fin.cons_zero]
  rfl

theorem combine (x : Cipher) (h : Fiber.readsLast o) :
    Hybrid.query (Shared.Circuit.push x f) o =
    History.combine (decide (o.1 + o.2 = 0)) x (f (o.1+o.2-1)) := by
  obtain ⟨i,j⟩ := o
  change i = 0 ∨ j = 0 at h
  rcases h with rfl|rfl
  · cases j with
    | zero => rfl
    | succ j =>
      simp only [Nat.zero_add]
      rfl
  cases i with
  | zero => rfl
  | succ i =>
    rw [Hybrid.query,swap_query]
    rfl

theorem joined (a : Op) (h : Fiber.readsLast a) (u : Vector) :
    Hybrid.query (next t k f o u) a = query σ t T (decide (a.1 + a.2 = 0))
      (Response.lowPhase S E (Hybrid.query f o) 0) R (f (a.1+a.2-1)) u := by
  unfold next Logged.advance
  rw [combine f a _ h]
  unfold Logged.out ColumnLaw.observe
  simp only [Seam.frame,Seam.output σ t T R _ (Seam.bins_pick σ (Seam.bins u))]
  rfl
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
