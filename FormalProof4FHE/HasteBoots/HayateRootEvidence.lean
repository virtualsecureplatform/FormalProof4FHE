module
public import FormalProof4FHE.HasteBoots.HayateOpeningHeader
public import FormalProof4FHE.HasteBoots.HayateStatementPair

@[expose] public section
/-!
# Authentication layouts determined by the public frames

The comparison preserves the number of tables, the individual
heights, the lift bit, the cap and the ordered commitments.
The contexts are checked separately against the parameter log.
-/
namespace FormalProof4FHE.HasteBoots.HayateRootEvidence

open NativeRootMessage (Digest)
open HayateHistory (Page)
open HayatePayload (parent atSlot)
open HayateLocations (Version)
open HayateParentBytes (Primary Secondary direct firstBorrow lastBorrow)
open HayateSetupBytes (roots Roots)
open HayateStatementReader (mainHeader keyHeader)
open HayateParentRoots (rotation switching mainRoots keyRoots flatten block switchBlock)
open HayateAnnouncements (Header header)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

variable {v : Version} {k r : ℕ} {prof : Protocol16BlowupProfile}
    (small : k ≤ 1024) (p q : Page) (x : Primary v k) (y : Secondary v k)
    (m : Main prof r) (w : Key prof k)

def Data (d : Roots 2) (d' : Roots 12) :=
  (direct v k →
    atSlot (parent p) firstBorrow 0 = some ((roots 2 (by decide)).encode d) ∧
    atSlot (parent q) firstBorrow 0 = some ((roots 2 (by decide)).encode d) ∧
    atSlot (parent q) lastBorrow 0 = some ((roots 12 (by decide)).encode d')) ∧
  HayateOpeningHeader.main small (mainHeader x d 0) = header m.source ∧
  HayateOpeningHeader.key small (keyHeader y d' 0) = header w.source

def Connected := ∃ d d', Data small p q x y m w d d'

def commits (h : Header) := List.ofFn h.2.commit
def heights (h : Header) := List.ofFn h.2.rows

variable {d : Roots 2} {d' : Roots 12}

theorem ordered (ok : Data small p q x y m w d d') :
    List.ofFn m.source.layout.commit = rotation x d ∧
    List.ofFn w.source.layout.commit = switching y d' := by
  change commits (header m.source) = _ ∧ commits (header w.source) = _
  rw [← ok.2.1,← ok.2.2]
  exact ⟨HayateParentRoots.values _ (HayateParentRoots.size x d),
    HayateParentRoots.values _ (HayateParentRoots.key_size y d')⟩

theorem geometry (ok : Data small p q x y m w d d') :
    List.ofFn m.source.layout.rows =
      List.ofFn (fun i : Fin (HayateGeometry.tables v k) => HayateGeometry.height v k i.val) ∧
    List.ofFn w.source.layout.rows =
      List.ofFn (fun _ : Fin (HayateLocations.keyCount k) => (1 : ℕ)) := by
  change heights (header m.source) = _ ∧ heights (header w.source) = _
  rw [← ok.2.1,← ok.2.2]
  exact ⟨rfl,rfl⟩

def mainOffset (v : Version) (k : ℕ) :=
  (if direct v k then 18 else HayateGeometry.stride v)*k

def keyOffset (v : Version) (k : ℕ) := (if direct v k then 14 else 26)*k

theorem section_eq (a b c : List Digest) (i n : ℕ) (ha : a.length = i) (hb : b.length = n) :
    (((a ++ b ++ c).drop i).take n) = b := by
  rw [← ha,← hb,List.append_assoc,List.drop_left,List.take_left]

theorem keys (ok : Data small p q x y m w d d') (copy : HayatePublicClaim.repeated x y) :
    ((List.ofFn m.source.layout.commit).drop (mainOffset v k)).take 16 = List.ofFn x.1.1 ∧
    ((List.ofFn w.source.layout.commit).drop (keyOffset v k)).take 13 = List.ofFn x.1.2.2.2 := by
  obtain ⟨a,b⟩ := ordered _ _ _ _ _ _ _ ok
  rw [a,b,rotation,switching,copy.1]
  exact ⟨section_eq _ _ _ _ _ (HayateParentRoots.length _ _ (HayateParentRoots.block_length x))
      List.length_ofFn,
    section_eq _ _ _ _ _ (HayateParentRoots.length _ _ (HayateParentRoots.switch_length y))
      List.length_ofFn⟩

end
end FormalProof4FHE.HasteBoots.HayateRootEvidence
