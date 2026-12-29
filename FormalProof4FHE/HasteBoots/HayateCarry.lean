module
public import FormalProof4FHE.HasteBoots.HayateReversible

@[expose] public section
/-!
# Adding a private register to a circuit

The register can store a previously measured outcome during
subsequent verification. It starts at a fixed basis vector and
is untouched by the prover.
-/
namespace FormalProof4FHE.HasteBoots.HayateCarry

open HayateClean (Work attach transport)
open HayateRandomTape (Table)
open HayateWave (Wave amp mass cut)
open HayateWorkspace (extend relabel compose)
open HayateReversible (Circuit run)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 19500

variable {D X R C : Type}

def turn (D X R C : Type) : Work D X (C × R) ≃ C × Work D X R where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : Circuit D X R) (t : Table D X)

theorem equal (u : Circuit D X R) (n : ℕ) (init : u.init = p.init)
    (each : ∀ j < n, u.query j = p.query j ∧ u.step j = p.step j) :
    run u t n = run p t n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    obtain ⟨a,b⟩ := each n n.lt_succ_self
    rw [run,run,ih (fun j h => each j (by omega)),a,b]

variable (a : Equiv.Perm (Work D X R))

def finish (q : ℕ) : Circuit D X R where
  init := if q = 0 then p.init ∘ a.symm else p.init
  small := by
    split
    · exact (HayateSide.perm a.symm p.init).le.trans p.small
    exact p.small
  query := p.query
  step j := if j+1 = q then compose (relabel a) (p.step j) else p.step j

theorem last (q : ℕ) : run (finish p a q) t q = run p t q ∘ a.symm := by
  cases q with
  | zero => rfl
  | succ q =>
    have prior : run (finish p a (q+1)) t q = run p t q := by
      apply equal
      · simp [finish]
      intro j h
      simp [finish,h.ne]
    rw [run,prior,run]
    simp only [finish,ite_true,HayateWorkspace.comp,HayateWorkspace.move]

variable [Fintype C] [DecidableEq C] (c : C)

def put (v : Wave (Work D X R)) := attach c v ∘ turn D X R C

omit [DecidableEq D] [DecidableEq X] [DecidableEq R] in
theorem total (v : Wave (Work D X R)) : mass (put c v) = mass v :=
  (Equiv.sum_comp (turn D X R C) (fun i => ‖attach c v i‖^2)).trans (HayateClean.total_at c v)

def enlarge : Circuit D X (C × R) where
  init := put c p.init
  small := by rw [amp,total]; exact p.small
  query j x y := Equiv.prodCongr (Equiv.refl C) (p.query j x y)
  step j := transport (turn D X R C) (extend C (p.step j))

theorem exact (q : ℕ) : run (enlarge p c) t q = put c (run p t q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [run,ih,run]
    let v := run p t j ∘ (HayateXor.answer (p.query j) t).symm
    change (transport (turn D X R C) (extend C (p.step j))).matrix *ᵥ
      (attach c v ∘ turn D X R C) = _
    rw [HayateClean.move,HayateClean.operate_at]
    rfl

end
end FormalProof4FHE.HasteBoots.HayateCarry
