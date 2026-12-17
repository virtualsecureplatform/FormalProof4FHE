module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeKeys
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGenerated

@[expose] public section
/-! Within each bank, descriptor positions distinguish the honest commitments.
Only a collision on the actual digest inputs can merge distinct source slots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRootBinding
open InputIndexedOracle NativeTranscript
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRegistry (rotation group sourceSlot)
open WhirHonestNativeKeys (desc commitments install)
open WhirHonestNativeSources (Bound)
open WhirHonestTree (digest)
open WhirPbsRows (Ciphertext)
open NativeRootMessage (Digest)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc rc : Digest)

theorem distinct : Function.Injective (group t x y w lc) := by
  intro i j h
  have a := congrArg (fun d => d.slot.val) h
  have b := congrArg (fun d => d.count.val) h
  apply Fin.ext
  unfold group at a b
  split_ifs at a b <;> dsimp only at a b <;> first | omega | exact absurd b (by decide)

theorem slots : Function.Injective sourceSlot := by
  intro i j h
  have e := congrArg Fin.val h
  apply Fin.ext
  unfold sourceSlot at e
  split_ifs at e <;> dsimp only at e <;> omega

theorem separate : Function.Injective (desc t x y w rc) := by
  intro i j h
  have a := congrArg (fun d => d.slot.val) h
  have b := congrArg (fun d => d.count.val) h
  apply Fin.ext
  unfold desc at a b
  split_ifs at a b <;> dsimp only at a b <;> first | omega | exact absurd b (by decide)

def left := WhirLiftCache.bound lc ∘ group t x y w lc ∘ sourceSlot
def right := WhirMultiProof.bound rc ∘ desc t x y w rc

structure Clean : Prop where
  br : Set.InjOn (digest w) (Set.range (left t x y w lc))
  ks : Set.InjOn (digest w) (Set.range (right t x y w rc))

theorem consistent (h : Clean t x y w lc rc) :
    Bound (install t w lc rc) x y (rotation t x y w lc) (commitments t x y w rc) := by
  constructor
  · intro i j eq
    have e := h.br (Set.mem_range_self i) (Set.mem_range_self j) eq
    have same := slots (distinct t x y w lc (WhirLiftCache.bound_inj lc e))
    subst j
    exact fun _ _ => rfl
  · intro i j eq
    have e := h.ks (Set.mem_range_self i) (Set.mem_range_self j) eq
    have same := separate t x y w rc (WhirMultiProof.bound_inj rc e)
    subst j
    exact fun _ _ => rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRootBinding
