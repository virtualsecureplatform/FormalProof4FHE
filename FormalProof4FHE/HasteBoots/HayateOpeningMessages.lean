module
public import FormalProof4FHE.HasteBoots.HayateWhirRoots

@[expose] public section
/-!
# Public messages between BatchFold and the scalar opening

The two DEEP points precede both row replies in the view.
The scalar proof follows the r row challenges and two shifts.
The switching opening uses just one shared eta challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningMessages

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateSumcheck (Claim Messages)
open HayateWhirScript (Proof)
open HayateCandidates (Row)
open HayateBundles (Matrix)
open HayateWhirMessages (atTime available rotation switching liftData plainData)
open HayateOpeningScript (Replies)
open HayateOpeningPrefix (Claims)
open HayateBatchScript (Batch)
open HayateStagePrefix (Size)
open HayateGuide (Guide)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

variable {r g : ℕ} (prof : Protocol16BlowupProfile) (db : Cache)

def lift (answers : Replies r) (y : K) (p : HayateSuffix.Main) (i : ℕ) :=
  (atTime 2 answers i,
   atTime (2+(HayateRowScript.bill r).length)
     (liftData y p (i-2-(HayateRowScript.bill r).length)) i)

def plain (y : K) (p : HayateSuffix.Key) (i : ℕ) := atTime 1 (plainData y p (i-1)) i

theorem key (small : g ≤ 1024) (ctx : Digest)
    (v : Claims (HayateKey.size prof) (26*g+13))
    {y z : K} {p q : HayateSuffix.Key} (l : List Tape)
    (eq : plain y p l.length = plain z q l.length) :
    (HayateOpeningPrefix.switching prof small).view ⟨v,y,switching prof db ctx p⟩ l =
      (HayateOpeningPrefix.switching prof small).view ⟨v,z,switching prof db ctx q⟩ l := by
  unfold HayateOpeningPrefix.switching
  apply HayateDelivered.bind
  · exact fun _ => rfl
  intro pos
  have msg := available eq pos
  apply HayateWhirMessages.plain prof db ctx
  rw [List.length_drop]
  exact msg

theorem main (v : Claims (HayatePcs.mainSize prof) r)
    {a b : Replies r} {x y : K} {p q : HayateSuffix.Main} {ctx ctx' : Digest}
    (l : List Tape) (eq : lift a x p l.length = lift b y q l.length) :
    (HayateOpeningPrefix.rotation prof).view ⟨v,a,x,rotation prof db ctx p⟩ l =
      (HayateOpeningPrefix.rotation prof).view ⟨v,b,y,rotation prof db ctx' q⟩ l := by
  obtain ⟨answers,rest⟩ := Prod.mk.inj eq
  unfold HayateOpeningPrefix.rotation
  apply HayateDelivered.bind
  · exact fun _ => rfl
  intro first
  apply HayateDelivered.bind
  · exact fun _ => rfl
  intro second
  have one : [false].length = 1 := rfl
  rw [List.length_drop] at second
  obtain rfl := available answers (by omega)
  apply HayateDelivered.bind
  · exact fun _ => rfl
  intro rows
  simp only [List.length_drop] at rows
  have msg := available rest (by omega)
  rw [HayateWhirMessages.rotation_context prof db ctx' ctx q]
  apply HayateWhirMessages.lifted prof db ctx
  simp only [List.length_drop,one,Nat.sub_sub]
  simp only [Nat.sub_sub] at msg
  exact msg

end
end FormalProof4FHE.HasteBoots.HayateOpeningMessages
