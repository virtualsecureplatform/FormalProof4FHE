module
public import FormalProof4FHE.HasteBoots.HayateSwitchDialogue
public import FormalProof4FHE.HasteBoots.HayateSwitchPaths

@[expose] public section
/-! Several initial row challenges come from one XOF request. Count the loss
on the whole uniform vector by summing over its first coordinate. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

variable {X E : Type} [Fintype X] [Nonempty X] [Field E] [Fintype E] {D n d : ℕ}

def losses (D n : ℕ) (k : X → Game) := univ.filter fun x => ¬Bounded D n (k x)

theorem loss_one {k : X → Game} (h : Bounded D n (.draw k)) :
    1 ≤ n ∧ (losses D (n-1) k).card * D ≤ Fintype.card X := by
  cases h with
  | step bad small rest =>
    refine ⟨Nat.succ_pos _,(Nat.mul_le_mul_right D (card_le_card ?_)).trans small⟩
    intro x hx
    exact Classical.byContradiction fun h => (mem_filter.mp hx).2 (rest x h)


omit [Field E] in
theorem loss_sum (k : (Fin (d+1) → E) → Game) :
    (losses D n k).card =
      ∑ x : E, (losses D n (fun γ : Fin d → E => k (Fin.cons x γ))).card := by
  unfold losses
  simp only [card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => E)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem loss_rows (large : 1 < D) (k : (Fin d → E) → Game)
    (h : Bounded D n (drawRows d k)) :
    d ≤ n ∧ (losses D (n-d) k).card * D ≤ d * Fintype.card (Fin d → E) := by
  induction d generalizing n with
  | zero =>
    have eq : losses D (n-0) k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      rw [Subsingleton.elim v Fin.elim0] at hv
      exact (mem_filter.mp hv).2 h
    rw [eq]
    simp
  | succ d ih =>
    rw [drawRows] at h
    let g := fun x : E => drawRows d fun γ => k (Fin.cons x γ)
    obtain ⟨pos,small⟩ := loss_one (k := g) h
    let bad := losses D (n-1) g
    have good : ∃ x, Bounded D (n-1) (g x) := by
      by_contra! none
      have eq : bad = univ := by ext x; simp [bad,losses,none]
      change bad.card * D ≤ _ at small
      rw [eq,card_univ] at small
      exact (not_lt_of_ge small)
        (by simpa using Nat.mul_lt_mul_of_pos_left large (Fintype.card_pos (α := E)))
    obtain ⟨x,hx⟩ := good
    have len := (ih _ hx).1
    refine ⟨by omega,?_⟩
    have each (z : E) :
        (losses D (n-(d+1)) (fun γ : Fin d → E => k (Fin.cons z γ))).card * D ≤
          d * Fintype.card (Fin d → E) +
            if z ∈ bad then Fintype.card (Fin d → E) * D else 0 := by
      split
      · exact (Nat.mul_le_mul_right D (card_le_univ _)).trans (Nat.le_add_left _ _)
      · rename_i hz
        have live : Bounded D (n-1) (g z) := Classical.byContradiction fun h =>
          hz (mem_filter.mpr ⟨mem_univ _,h⟩)
        rw [add_zero, show n - (d+1) = n-1-d by omega]
        exact (ih _ live).2
    rw [loss_sum,sum_mul]
    refine (sum_le_sum fun z _ => each z).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,nsmul_eq_mul,Fintype.card_congr (Fin.consEquiv
        (fun _ : Fin (d+1) => E)).symm,Fintype.card_prod]
    change bad.card * D ≤ _ at small
    calc
      _ = Fintype.card E * (d * Fintype.card (Fin d → E)) +
            (bad.card * D) * Fintype.card (Fin d → E) := by simp only [Nat.cast_id]; ring
      _ ≤ _ := by
        refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _).trans_eq ?_
        ring

set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

variable {Y : Type} [Fintype Y]

/-- The local raw rate includes suspension and up to three interactive
coordinates. A decoder need only prove this once for arbitrary events. -/
structure Sampler (Y X : Type) [Fintype Y] [Fintype X] where
  read : Y → Option X
  lift : ∀ (event : X → Prop) [DecidablePred event], (univ.filter event).card * 2^268 ≤ 3 * Fintype.card X →
    (univ.filter fun y => (read y).elim True event).card * 2^266 ≤ Fintype.card Y

abbrev Script (Y : Type) [Fintype Y] := Dialogue Y (2^268) (2^266)

def Sampler.one (s : Sampler Y X) : Request Y X (2^268) (2^266) where
  read := s.read
  experiment := Game.draw
  cost := 1
  positive := by decide
  certify n k h := by
    obtain ⟨pos,le⟩ := loss_one h
    exact ⟨pos,s.lift (fun x => ¬Bounded (2^268) (n-1) (k x)) (le.trans (by omega))⟩

def Sampler.rows (s : Sampler Y (Fin d → E)) (pos : 0 < d) (cap : d ≤ 3) :
    Request Y (Fin d → E) (2^268) (2^266) where
  read := s.read
  experiment := drawRows d
  cost := d
  positive := pos
  certify n k h := by
    obtain ⟨len,le⟩ := loss_rows (by decide) k h
    exact ⟨len,s.lift (fun x => ¬Bounded (2^268) (n-d) (k x)) (le.trans (Nat.mul_le_mul_right _ cap))⟩

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
