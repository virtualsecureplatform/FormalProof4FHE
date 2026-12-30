module
public import FormalProof4FHE.HasteBoots.HayateWideReversible
public import FormalProof4FHE.HasteBoots.HayatePost

@[expose] public section
/-! Keep the measured outcome while appending a query at a new
address. The additional work register starts in a fixed basis state. -/
namespace FormalProof4FHE.HasteBoots.HayateWide

open NativeRootMessage (Digest)
open HayatePurification (Hash)
open HayateWave (Wave amp mass cut)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTwoOracles (Op Program)
open HayateAverage (mean)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {D X Y T R : Type}

open HayateClean (Work attach total_at operate_at transport)
open HayateWorkspace (extend relabel)

namespace Reversible

open HayateWorkspace (compose)
open HayateCarry (put total)
namespace Post
variable {C : Type}

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (p : Circuit D X Y R) (t : Oracle D X Y)

theorem equal (u : Circuit D X Y R) (n : ℕ) (init : u.init = p.init)
    (each : ∀ j < n, u.query j = p.query j ∧ u.step j = p.step j) :
    run u t n = run p t n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    obtain ⟨a,b⟩ := each n n.lt_succ_self
    rw [run,run,ih (fun j h => each j (by omega)),a,b]

variable (a : Equiv.Perm (Work D X R))

def finish (q : ℕ) : Circuit D X Y R where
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

def enlarge : Circuit D X Y (C × R) where
  init := put c p.init
  small := by rw [amp,total]; exact p.small
  query j x y := Equiv.prodCongr (Equiv.refl C) (p.query j x y)
  step j := transport (HayateCarry.turn D X R C) (extend C (p.step j))

theorem exact (q : ℕ) : run (enlarge p c) t q = put c (run p t q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [run,ih,run]
    let v := run p t j ∘ (answer (p.query j) t).symm
    change (transport (HayateCarry.turn D X R C) (extend C (p.step j))).matrix *ᵥ
      (attach c v ∘ HayateCarry.turn D X R C) = _
    rw [HayateClean.move,HayateClean.operate_at]
    rfl

variable (p : Circuit D X Y R) (q : ℕ) (g : Action D X Y R)

def appendCall : Circuit D X Y R where
  init := p.init
  small := p.small
  query j := if j = q then g else p.query j
  step j := if j = q then relabel (Equiv.refl _) else p.step j

theorem appended (t : Oracle D X Y) :
    run (appendCall p q g) t (q+1) = run p t q ∘ (answer g t).symm := by
  have prev : run (appendCall p q g) t q = run p t q := by
    apply equal p t (appendCall p q g) q rfl
    intro j hj
    simp [appendCall,hj.ne]
  rw [run,prev]
  simp only [appendCall,ite_true,HayateWorkspace.move]
  rfl

end Post

end Reversible

end
end FormalProof4FHE.HasteBoots.HayateWide
