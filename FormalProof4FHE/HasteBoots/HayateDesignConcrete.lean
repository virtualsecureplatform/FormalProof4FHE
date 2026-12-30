module
public import FormalProof4FHE.HasteBoots.HayateDesignSetup
public import FormalProof4FHE.HasteBoots.NativeNTTRoots

@[expose] public section
/-! The joint failure event for the Goldilocks stages, including root validation. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

open NativeFields NativeNTTRoots HayateOrbit WhirParameters

abbrev Setup := ∀ i, Weights Goldilocks i

def Good (g : Fin 6 → Goldilocks) (a : Setup) :=
  ∀ i, let s := stage i
       let C := fun j v => projected (k := s.K) (g i) (a i) j v
       (∀ y, design Goldilocks (agreeing C y) s.t s.w) ∧ lists univ C s.A s.w

def exceptions {T : Type} [Fintype T] (P : T → Prop) := univ.filter fun a => ¬P a

/-- At most six times 2^(-268) of the uniform assignments violate the property. -/
def setupBound {T : Type} [Fintype T] (P : T → Prop) :=
  (exceptions P).card * 2^268 ≤ 6 * Fintype.card T

def halfBits (i : Fin 6) := (stage i).N.log2 - 1

theorem powers : ∀ i, (stage i).N = 2^(halfBits i + 1) ∧ halfBits i ≤ 31 := by
  decide +kernel

private theorem bad_le {T : Type} [Fintype T] (P : T → Prop) (bad : Finset T)
    (small : bad.card * 2^268 ≤ 6 * Fintype.card T)
    (ok : ∀ a ∉ bad, P a) :
    setupBound P := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) small
  exact fun a ha => Classical.byContradiction fun hn => (mem_filter.mp ha).2 (ok a hn)

private theorem witness {T : Type} [Fintype T] [Nonempty T] (P : T → Prop)
    (small : setupBound P) :
    ∃ a, P a := by
  by_contra! none
  unfold setupBound exceptions at small
  rw [show (univ.filter fun a => ¬P a) = univ from
      eq_univ_of_forall fun a => mem_filter.mpr ⟨mem_univ _,none a⟩,card_univ] at small
  have positive : 0 < Fintype.card T := Fintype.card_pos
  omega

/-- The half-power equation checked on the returned WHIR domain root suffices. -/
theorem checked_setup (g : Fin 6 → Goldilocks)
    (checked : ∀ i, g i ^ (2 ^ halfBits i) = -1) :
    setupBound (Good g) := by
  have roots (i) : IsPrimitiveRoot (g i) (stage i).N := by
    rw [(powers i).1]
    exact NTTRootCheck.primitive_of_half_power _ _ goldilocks_odd (checked i)
  obtain ⟨bad,small,good⟩ := all_stages (F := Goldilocks) goldilocks_card g roots
  have size : bad.card * 2^268 ≤ 6 * Fintype.card Setup := by
    refine small.trans (le_of_eq (congrArg (6 * ·) ?_))
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  exact bad_le (Good g) bad size good

def roots (i : Fin 6) := goldilocksRoot (halfBits i)

theorem gold_setup : setupBound (Good roots) := by
  apply checked_setup
  intro i
  exact (NTTRootCheck.half_power_iff _ _ goldilocks_odd).mpr
    (goldilocksRoot_primitive _ (powers i).2)

theorem good_exists : ∃ a, Good roots a := by
  exact witness (Good roots) gold_setup

end
end FormalProof4FHE.HasteBoots.HayateDesign
