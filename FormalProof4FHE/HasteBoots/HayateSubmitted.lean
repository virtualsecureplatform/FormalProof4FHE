module
public import FormalProof4FHE.HasteBoots.HayateDelivered

@[expose] public section
/-!
# Submitted messages for one repetition or gate

Only the active invocation of a packed check is needed. For
shared-key checks the fold coins are computed from previous tapes.
For gate checks the residual tables are public maps. These data
do not include terminal values or any reconstructed word.
-/
namespace FormalProof4FHE.HasteBoots.HayateDelivered

open HayateGuide (Guide)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateScript (Script)
open HayatePacked (Shape Rows)
open HayateNative (Product FusedGate Prefix Batch Fused Prefixed Switching)
open HayateSingle (Plain)
open HayateComponentPrefix (pair)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {r d n t g k e : ℕ}

def shared (u : HayateProducts.Proof r d n t g) (i : ℕ) :=
  (u.data,each (n := 6) (n+2) (fun j => packed (u.proofs j)) (i-1))

theorem repeated (p : Pool (Tuple r)) (u v : HayateProducts.Proof r d n t g) (l : List Tape)
    (eq : shared u l.length = shared v l.length) :
    HayatePackedPrefix.shared.view (p,u) l = HayatePackedPrefix.shared.view (p,v) l := by
  obtain ⟨data,h⟩ := Prod.mk.inj eq
  unfold HayatePackedPrefix.shared
  apply bind
  · intro _
    exact congrArg (Prod.mk p) data
  intro _
  simp only [Guide.map]
  apply sequence
  intro i lo hi
  rw [List.length_replicate] at lo hi
  have hh : each (n := 6) ((List.replicate (n+2) false).length) (fun j => packed (u.proofs j))
      (l.drop [true].length).length =
      each (n := 6) ((List.replicate (n+2) false).length) (fun j => packed (v.proofs j))
      (l.drop [true].length).length := by
    rw [List.length_replicate,List.length_drop]
    exact h
  have w := atIndex hh i (by simpa only [List.length_replicate] using lo)
    (by simpa only [List.length_replicate] using hi)
  simp only [Guide.pull,data]
  exact zero _ _ _ _ _ w

def gate (u : FusedGate r) (i : ℕ) :=
  (u.residual,product u.mono (i-18))

theorem fused (bs : List Bool) (p : Pool (Tuple r)) (u v : FusedGate r) (l : List Tape)
    (eq : gate u l.length = gate v l.length) :
    (HayateComponentPrefix.fused (bs := bs)).view (p,u) l =
      (HayateComponentPrefix.fused (bs := bs)).view (p,v) l := by
  obtain ⟨res,h⟩ := Prod.mk.inj eq
  unfold HayateComponentPrefix.fused
  apply both
  · intro _
    exact congrArg (Prod.mk p) res
  intro _
  apply multiple bs
  rw [List.length_drop]
  exact h

def sums (u : Prefix r k e) (i : ℕ) := (product u.mono i,u.finalSum)

theorem prefix_gate (bs : List Bool) (p : Pool (Tuple r)) (u v : Prefix r k e) (l : List Tape)
    (eq : sums u l.length = sums v l.length) :
    (HayateComponentPrefix.prefixed (bs := bs)).view (p,u) l =
      (HayateComponentPrefix.prefixed (bs := bs)).view (p,v) l := by
  obtain ⟨prod,h⟩ := Prod.mk.inj eq
  unfold HayateComponentPrefix.prefixed
  apply both
  · exact fun _ => multiple bs _ _ _ _ prod
  exact fun _ => congrArg (Prod.mk p) h

end
end FormalProof4FHE.HasteBoots.HayateDelivered
