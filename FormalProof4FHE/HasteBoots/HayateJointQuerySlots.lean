module
public import FormalProof4FHE.HasteBoots.HayateJointQueryDirectory

@[expose] public section
/-! Replaying an accepted directory only requires answers at its logged group and slot inputs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

open WhirTableSlots (Tables)
namespace Directory
variable {t cap : ℕ} (u : Tables t) (ok : WhirTableSlots.Valid u cap) (fit : cap < 2^64)
    {H G : Hash}

theorem again (same : EqualOn H G (queries u ok fit H)) :
    queries u ok fit G = queries u ok fit H ∧
    (resolve u ok fit G ↔ resolve u ok fit H) := by
  have first (g : Group u) : G (groupInput (shape u ok fit g)) =
      H (groupInput (shape u ok fit g)) :=
    same.left _ (List.mem_ofFn.mpr ⟨g,rfl⟩)
  have slot (g : Group u) (s : Fin (WhirTableSlots.count u (rep u g))) :
      let j := owner u ok ⟨g,s⟩
      digest G (shape u ok fit g) (u.desc j).slot = digest H (shape u ok fit g) (u.desc j).slot := by
    dsimp only [digest]
    rw [first]
    refine same.right _ (List.mem_ofFn.mpr ⟨owner u ok ⟨g,s⟩,?_⟩)
    rw [owner_group]
  refine ⟨?_,?_⟩
  · simp only [queries,first]
  simp only [resolve,slot]

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
