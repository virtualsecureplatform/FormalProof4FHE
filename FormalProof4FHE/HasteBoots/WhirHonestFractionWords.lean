module
public import FormalProof4FHE.HasteBoots.WhirHonestLevels

@[expose] public section
/-! Derive the fraction witnesses from the four received top words.
Only the leaf denominators must be nonzero. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFractionWords
open WhirGoldFour (K)
open WhirOtp (Memory pad)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirTopFraction (Row cells rational start)
open WhirAuxBuilder (unmask)
open WhirGkrRewind (Exact Level tree)
open WhirGkrTree (Nonzero)
open WhirClaimWords (encode decoded)
noncomputable section

variable {s : Setup} {n m : ℕ} (v : Level s (s.layers+1)) (i : Row s)

theorem rootNonzero (nz : Nonzero v i) : Nonzero (tree v 0 (Nat.zero_le _)) i := by
  have all := WhirGateSteps.rewind (k := s.layers)
    (fun k => ∀ h : k ≤ s.layers, Nonzero (tree v k h) i)
    (by intro h; rw [WhirGkrRewind.root_leaf]; exact nz)
    (by
      intro j ih h
      rw [WhirGkrRewind.branch j v]
      intro u
      exact mul_ne_zero (ih j.isLt (false,u)) (ih j.isLt (true,u)))
  exact all (Nat.zero_le _)

variable (c : Chain s n m) (a : Memory)

def den :=
  let x := cells s c.stage.top i
  unmask a x.q0 * unmask a x.q1

def word (j : Fin 7) (z : K) (f : Fin 4 → Bool) :=
  encode (z + pad a (start s + 28*i.val + 4*j.val)) f

structure Written : Prop where
  sums : ∃ f, c.stage.top.sums i = word i a 4 (rational (cells s c.stage.top i) a) f
  dens : ∃ f, c.stage.top.dens i = word i a 5 (den i c a) f
  invs : ∃ f, c.stage.top.invs i = word i a 6 (den i c a)⁻¹ f

theorem read (root : Exact c a 0 (Nat.zero_le _) (tree v 0 (Nat.zero_le _)))
    (nz : Nonzero v i) (h : Written i c a) :
    WhirTopFraction.Valid (cells s c.stage.top i) a := by
  let x := cells s c.stage.top i
  have nonzero := rootNonzero v i nz
  have q0 : unmask a x.q0 = tree v 0 (Nat.zero_le _) i 1 (false,()) := congrFun (root i) 2
  have q1 : unmask a x.q1 = tree v 0 (Nat.zero_le _) i 1 (true,()) := congrFun (root i) 3
  obtain ⟨f,eq⟩ := h.dens
  have denominator : unmask a x.den = den i c a := by
    simp only [x,unmask,cells,WhirTopFraction.slot,eq,word,decoded,add_sub_cancel_right]
  refine ⟨denominator,?_,q0.symm ▸ nonzero (false,()),q1.symm ▸ nonzero (true,()),?_⟩
  · obtain ⟨g,inv⟩ := h.invs
    change unmask a x.inv = (unmask a x.den)⁻¹
    rw [denominator]
    simp only [x,unmask,cells,WhirTopFraction.slot,inv,word,decoded,add_sub_cancel_right]
  · obtain ⟨g,sum⟩ := h.sums
    change WhirMultiProof.extValue (c.stage.top.sums i) -
      pad a (start s + 28*i.val + 4*(4 : Fin 7).val) = _
    rw [sum,word,decoded,add_sub_cancel_right]

end
end FormalProof4FHE.HasteBoots.WhirHonestFractionWords
