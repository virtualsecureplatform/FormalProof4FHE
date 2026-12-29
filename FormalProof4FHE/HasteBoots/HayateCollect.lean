module
public import FormalProof4FHE.HasteBoots.HayateScript

@[expose] public section
/-!
# Repeated checks with a shared candidate list

The iterations consume disjoint slots in the script. No independence
of the prover messages or terminal claims is required.
-/
namespace FormalProof4FHE.HasteBoots.HayateCollect

open HayateScript HayateChecks
noncomputable section

variable {n : ℕ} {A : Type} {bs : List Bool} {log : Log}

def calls (bs : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => bs ++ calls bs n

def sequence : (n : ℕ) → (Fin n → Script A bs) → Script (Fin n → A) (calls bs n)
  | 0, _ => .done Fin.elim0
  | n+1, f => (f 0).bind fun a =>
    (sequence n (Fin.tail f)).map fun rest => Fin.cons a rest

theorem individual {f : Fin n → Script A bs} {v : Fin n → A}
    (run : Runs log (sequence n f) v) : ∀ i, Runs log (f i) (v i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [sequence] at run
    obtain ⟨a,ha,rest⟩ := run.bind
    obtain ⟨w,hw,rfl⟩ := rest.map
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ i => simpa only [Fin.cons_succ] using! ih hw i

theorem counts (bs : List Bool) (n : ℕ) :
    (calls bs n).length = n * bs.length ∧ (calls bs n).count true = n * bs.count true := by
  induction n with
  | zero => simp [calls]
  | succ n ih => simp [calls,ih.1,ih.2,Nat.succ_mul,Nat.add_comm]

end
end FormalProof4FHE.HasteBoots.HayateCollect
