module
public import FormalProof4FHE.HasteBoots.HayateWhirMessages

@[expose] public section
/-!
# Extension words and messages supplied to the WHIR folds

The word at a layer is a function of the database, the shape
and the single root announced for this layer. Neither
the paths opening that word nor the values returned from those
paths can enter the public announcement.
-/
namespace FormalProof4FHE.HasteBoots.HayateWhirMessages

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateSumcheck (Claim Messages)
open HayateWhir (Frame)
open HayateWhirScript (Proof)
open HayateWhirPrefix (trim visible)
open HayateSuffix (Layer bits dimensions target)
open HayateReadout (ext)
open HayateDeclarations (depths)
open HayateCandidates (Row)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

open HayateSuffix (Shape)
open WhirClassicalRounds (draws)
open HayateRounds (schedule)
open HayateFront (mainTail keyTail)

variable {prof : Protocol16BlowupProfile} {lift : Bool} {i k d : ℕ}

def frozen (db : Cache) (ctx : Digest) (s : Shape prof lift i k d)
    (fit : bits prof lift i ≤ 21) (x : Layer k) :
    Frame (bits prof lift i) k d (draws (schedule prof true lift) i) :=
  { HayateSuffix.frame ctx s x with
    word := (HayateReadout.ext ctx x.tree.root i _ k fit).read db }

theorem layer (db : Cache) (ctx : Digest) (s : Shape prof lift i k d)
    (fit : bits prof lift i ≤ 21) {x y : Layer k} {count : ℕ}
    (root : x.tree.root = y.tree.root) (msg : shown x.msg count = shown y.msg count) :
    trim (frozen db ctx s fit x) count = trim (frozen db ctx s fit y) count := by
  simp only [trim,frozen,HayateSuffix.frame,root]
  rw [show (fun j : Fin k => if j.val ≤ count then x.msg j else 0) =
    (fun j => if j.val ≤ count then y.msg j else 0) from msg]

theorem book (db : Cache) (ctx : Digest) (s : Shape prof lift i k d)
    (fit : bits prof lift i ≤ 21) {x y : Layer k} (root : x.tree.root = y.tree.root) :
    HayateCandidates.source (frozen db ctx s fit x).params (frozen db ctx s fit x).word =
      HayateCandidates.source (frozen db ctx s fit y).params (frozen db ctx s fit y).word := by
  simp only [frozen,HayateSuffix.frame,root]

def rotation (prof : Protocol16BlowupProfile) (db : Cache) (ctx : Digest)
    (p : HayateSuffix.Main) : Proof 18 mainTail :=
  .next (frozen db ctx (dimensions prof).1 (depths prof).2.2.1 p.first) p.a
    (.next (frozen db ctx (dimensions prof).2.1 (depths prof).2.2.2.1 p.second) p.b
      (.last (frozen db ctx (dimensions prof).2.2.1 (depths prof).2.2.2.2.1 p.third)
        (target p.poly)))

def switching (prof : Protocol16BlowupProfile) (db : Cache) (ctx : Digest)
    (p : HayateSuffix.Key) : Proof 11 keyTail :=
  .next (frozen db ctx (dimensions prof).2.2.2.1 (depths prof).2.2.2.2.2.1 p.first) p.a
    (.last (frozen db ctx (dimensions prof).2.2.2.2 (depths prof).2.2.2.2.2.2 p.second)
      (target p.poly))

theorem rotation_context (prof : Protocol16BlowupProfile) (db : Cache) (x y : Digest)
    (p : HayateSuffix.Main) : rotation prof db x p = rotation prof db y p := rfl

theorem switching_context (prof : Protocol16BlowupProfile) (db : Cache) (x y : Digest)
    (p : HayateSuffix.Key) : switching prof db x p = switching prof db y p := rfl

def liftData (y : K) (p : HayateSuffix.Main) :=
  part 0 p.first.tree.root y fun i =>
    (shown p.first.msg i,part 4 p.second.tree.root p.a (fun j =>
      (shown p.second.msg j,part 4 p.third.tree.root p.b (fun k =>
        (shown p.third.msg k,atTime 4 p.poly k)) j)) i)

def plainData (y : K) (p : HayateSuffix.Key) :=
  part 0 p.first.tree.root y fun i =>
    (shown p.first.msg i,part 3 p.second.tree.root p.a (fun j =>
      (shown p.second.msg j,atTime 2 p.poly j)) i)

theorem lifted (prof : Protocol16BlowupProfile) (db : Cache) (ctx : Digest)
    {p q : HayateSuffix.Main} {x y : K} (l : List Tape)
    (eq : liftData x p l.length = liftData y q l.length)
    (v : Fin (HayatePcs.mainSize prof) → K) (c : Claim) :
    visible ((HayateFront.main prof x (rotation prof db ctx p)).proof (HayatePcs.params prof) v) c l =
      visible ((HayateFront.main prof y (rotation prof db ctx q)).proof (HayatePcs.params prof) v) c l := by
  unfold HayateFront.Head.proof HayateFront.main rotation
  refine step rfl eq (fun root => ?_) ?_ c
  · exact book db ctx (dimensions prof).1 _ root
  intro r tail h c
  obtain ⟨m,rest⟩ := Prod.mk.inj h
  refine step (layer _ _ _ _ r m) rest (fun root => ?_) ?_ c
  · exact book db ctx (dimensions prof).2.1 _ root
  intro s tail h c
  obtain ⟨m,rest⟩ := Prod.mk.inj h
  refine step (layer _ _ _ _ s m) rest (fun root => ?_) ?_ c
  · exact book db ctx (dimensions prof).2.2.1 _ root
  intro u tail h c
  obtain ⟨m,poly⟩ := Prod.mk.inj h
  exact terminal (layer _ _ _ _ u m) poly c

theorem plain (prof : Protocol16BlowupProfile) (db : Cache) (ctx : Digest)
    {p q : HayateSuffix.Key} {x y : K} (l : List Tape)
    (eq : plainData x p l.length = plainData y q l.length)
    (v : Fin (HayateKey.size prof) → K) (c : Claim) :
    visible ((HayateFront.key prof x (switching prof db ctx p)).proof (HayateKey.params prof) v) c l =
      visible ((HayateFront.key prof y (switching prof db ctx q)).proof (HayateKey.params prof) v) c l := by
  unfold HayateFront.Head.proof HayateFront.key switching
  refine step rfl eq (fun root => ?_) ?_ c
  · exact book db ctx (dimensions prof).2.2.2.1 _ root
  intro r tail h c
  obtain ⟨m,rest⟩ := Prod.mk.inj h
  refine step (layer _ _ _ _ r m) rest (fun root => ?_) ?_ c
  · exact book db ctx (dimensions prof).2.2.2.2 _ root
  intro u tail h c
  obtain ⟨m,poly⟩ := Prod.mk.inj h
  exact terminal (layer _ _ _ _ u m) poly c

end
end FormalProof4FHE.HasteBoots.HayateWhirMessages
