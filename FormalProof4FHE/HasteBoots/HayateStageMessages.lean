module
public import FormalProof4FHE.HasteBoots.HayateOpeningMessages

@[expose] public section
/-!
# Sending sparse claims before the opening

The request shape is fixed at entry. The sent value at variable j
is fixed two draws after the start of BatchFold, plus j preceding
variable draws. Only after all these draws does the next check
use the vector of final row evaluations.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageMessages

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

open HayateBatchScript (bill)
open HayateBatchPrefix (visible)
open HayateOpeningMessages (lift plain)

variable {d s m r q w g : ℕ} {size : Size} {A : Type}

def published (a : Batch d s m r q w) (rest : ℕ → A) (i : ℕ) :=
  (visible a i,atTime (bill d).length (a.opened,rest (i - (bill d).length)) i)

theorem complete (a b : Batch d s m r q w) {i : ℕ} (h : (bill d).length ≤ i)
    (eq : visible a i = visible b i) (opened : a.opened = b.opened) : a = b := by
  obtain ⟨req,sent⟩ := HayateBatchPrefix.known _ _ _ eq
  simp only [bill,List.length_cons,List.length_replicate] at h
  have sent_eq : a.sent = b.sent := funext fun j => sent j (by omega)
  cases a
  cases b
  simp only [Batch.mk.injEq]
  exact ⟨req,sent_eq,opened⟩

variable (prof : Protocol16BlowupProfile) (db : Cache)

theorem main (ys : Matrix (HayatePcs.mainSize prof) r)
    {a b : size.Sparse 18 r} {u v : Replies r} {x y : K} {p p' : HayateSuffix.Main}
    {ctx ctx' : Digest} (l : List Tape)
    (eq : published a (lift u x p) l.length = published b (lift v y p') l.length) :
    (HayateStagePrefix.Main.guide prof size).view
      ⟨ys,a,u,x,rotation prof db ctx p⟩ l =
    (HayateStagePrefix.Main.guide prof size).view
      ⟨ys,b,v,y,rotation prof db ctx' p'⟩ l := by
  obtain ⟨front,rest⟩ := Prod.mk.inj eq
  unfold HayateStagePrefix.Main.guide
  apply HayateDelivered.bind
  · intro _
    exact congrArg (fun z => (HayatePcs.mainCode prof,ys,z)) front
  intro ready
  obtain ⟨opened,h⟩ := Prod.mk.inj (available rest ready)
  obtain rfl := complete _ _ ready front opened
  apply HayateOpeningMessages.main prof db
  rw [List.length_drop]
  exact h

theorem key (small : g ≤ 1024) (ys : Matrix (HayateKey.size prof) (26*g+13)) (ctx : Digest)
    {a b : size.Sparse 11 (26*g+13)} {x y : K} {p p' : HayateSuffix.Key} (l : List Tape)
    (eq : published a (plain x p) l.length = published b (plain y p') l.length) :
    (HayateStagePrefix.Key.guide prof small size).view
      ⟨ys,a,x,switching prof db ctx p⟩ l =
    (HayateStagePrefix.Key.guide prof small size).view
      ⟨ys,b,y,switching prof db ctx p'⟩ l := by
  obtain ⟨front,rest⟩ := Prod.mk.inj eq
  dsimp only [HayateStagePrefix.Key.guide,id]
  apply HayateDelivered.bind
  · intro _
    exact congrArg (fun z => (HayateKey.code prof,ys,z)) front
  intro ready
  obtain ⟨opened,h⟩ := Prod.mk.inj (available rest ready)
  obtain rfl := complete _ _ ready front opened
  apply HayateOpeningMessages.key prof db small ctx
  rw [List.length_drop]
  exact h

end
end FormalProof4FHE.HasteBoots.HayateStageMessages
