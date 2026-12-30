module
public import FormalProof4FHE.HasteBoots.HayateProjectionProfile
public import FormalProof4FHE.HasteBoots.HayateFoldMLE

@[expose] public section
/-!
# One exceptional set for all prefixes of the three-fold experiment

The books must be fixed before sampling. Numeric bounds on their sizes
are inputs, for instance from the externally proved random code theorem.
-/
namespace FormalProof4FHE.HasteBoots.HayateOrbit.Profile
open Finset HayateAffineFold
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def limit (large : Bool) := (n large - agreement large + 1).choose 2
def perTape (large : Bool) := (m large * q ^ m large / q)^6
def prefixes := 1 + q + q^2 + q^3
def internal := 1 + q + q^2

theorem sample_cost (large : Bool) :
    0 < limit large ∧
    (prefixes * (Nat.choose 8 2 * perTape large * limit large) +
      internal * ((8*q).choose 3 * perTape large)) * 2^268 ≤
        (q ^ m large)^6 * limit large := by
  unfold limit
  simp only [chooseThree,Nat.choose_two_right]
  cases large <;> decide +kernel

variable {F P I R : Type} [Field F] [Fintype F] [Fintype I] (large : Bool)

abbrev Tape (large : Bool) (F : Type) := Fin 6 → Fin (m large) → F

def reader (index : I → Fin (m large) → Bool) (z : Tape large F) :
    (I → R → F) →ₗ[F] (Fin 6 → R → F) :=
  LinearMap.pi fun i => observe index (z i)

theorem common (order : Fintype.card F = q) (index : I → Fin (m large) → Bool)
    (inj : Function.Injective index)
    (nodes : Finset P) (parents : P → Finset (I → R → F))
    (children : P → Finset (F × (I → R → F)))
    (size : nodes.card ≤ prefixes)
    (active : (nodes.filter fun p => children p ≠ ∅).card ≤ internal)
    (lists : ∀ p ∈ nodes, (parents p).card ≤ 8 ∧ (children p).card ≤ 8*q) :
    ∃ bad : Finset (Tape large F),
      bad.card * 2^268 ≤ Fintype.card (Tape large F) ∧
      ∀ z ∉ bad, ∀ p ∈ nodes,
        ¬ collides (reader large index z) (parents p) ∧
        (remaining (children p) (reader large index z)).card < limit large := by
  have sep : separates univ (reader (R := R) (F := F) large index) (perTape large) := by
    have h := batch _ _ (kernel (F := F) (R := R) index inj) 6
    rw [order] at h
    exact h
  obtain ⟨bad,_,bound,ok⟩ := simultaneous _ _ _ sep nodes parents children (limit large)
  refine ⟨bad,?_,fun z hz => ok z (mem_univ _) hz⟩
  have pair : (∑ p ∈ nodes, (parents p).card.choose 2 * perTape large * limit large) ≤
      prefixes * (Nat.choose 8 2 * perTape large * limit large) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ size)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.choose_le_choose 2 (lists p hp).1))
  have triple : (∑ p ∈ nodes, (children p).card.choose 3 * perTape large) ≤
      internal * ((8*q).choose 3 * perTape large) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ active)
    rw [← smul_eq_mul,← sum_const,sum_filter]
    apply sum_le_sum
    intro p hp
    split
    · exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 3 (lists p hp).2)
    · rename_i no
      simp [not_ne_iff.mp no]
  rw [sum_add_distrib] at bound
  obtain ⟨pos,cost⟩ := sample_cost large
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm,show Fintype.card (Tape large F) = (q ^ m large)^6 by
    simp [Tape,order]]
  exact (Nat.mul_le_mul_right _ (bound.trans (Nat.add_le_add pair triple))).trans cost

/-- All nodes and all replies share one exceptional set. For padded
bundles, use the same observation on all rows, including zero padding. -/
theorem adaptive {W : Type} [AddCommGroup W] [Module F W]
    (order : Fintype.card F = q) (index : I → Fin (m large) → Bool)
    (inj : Function.Injective index)
    (nodes : Finset P) (parents : P → Finset (I → R → F))
    (children : P → Finset (F × (I → R → F)))
    (size : nodes.card ≤ prefixes)
    (active : (nodes.filter fun p => children p ≠ ∅).card ≤ internal)
    (lists : ∀ p ∈ nodes, (parents p).card ≤ 8 ∧ (children p).card ≤ 8*q) :
    ∃ bad : Finset (Tape large F),
      bad.card * 2^268 ≤ Fintype.card (Tape large F) ∧
      ∀ z ∉ bad, ∀ p ∈ nodes,
        let read := reader (R := R) large index z
        (∀ a ∈ parents p, ∀ b ∈ parents p, read a = read b → a = b) ∧
        ∀ (C : Fin (n large) → (I → R → F) →ₗ[F] W) (f g : Fin (n large) → W),
          covers univ C f g (agreement large) (children p) →
          ∀ r t, (¬ ∃ a b, joint univ C read f g r t (agreement large) a b) →
          (univ.filter fun x => ∃ v, candidate univ C read f g r t (agreement large) x v).card ≤
            n large - agreement large + 1 := by
  obtain ⟨bad,bound,h⟩ := common large order index inj nodes parents children size active lists
  refine ⟨bad,bound,?_⟩
  intro z hz p hp
  obtain ⟨distinct,few⟩ := h z hz p hp
  constructor
  · intro a ha b hb e
    by_contra d
    exact distinct ⟨a,ha,b,hb,d,e⟩
  · intro C f g book r t empty
    have cap : agreement large ≤ n large := (geometry large).2.2.1.le
    simpa only [card_univ,Fintype.card_fin] using
      preserve univ C f g (agreement large) book (by simpa) (reader large index z)
        (by simpa only [card_univ,Fintype.card_fin,limit] using few) r t empty
        (univ.filter fun x => ∃ v, candidate univ C (reader large index z)
          f g r t (agreement large) x v)
        (fun _ hx => (mem_filter.mp hx).2)

end
end FormalProof4FHE.HasteBoots.HayateOrbit.Profile
