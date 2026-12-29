module
public import FormalProof4FHE.HasteBoots.HayateRetryBoundary
public import FormalProof4FHE.HasteBoots.HayateProfileRecognition
public import FormalProof4FHE.HasteBoots.HayateParentBytes

@[expose] public section
/-!
# Executable order check for exported public statements

The plan includes the four structural entries of each kind.
Both late borrow lists in the direct layout are due at the
end of the respective early segment. The second segment starts
after every reported retry belonging to the first role.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixtureOrder

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open HayateLocations (Version)
open HayateParentBytes (direct name secondary firstBorrow lastBorrow)
open HayateDrawPlan (main key queries)
open HayateRetryBoundary (switchStart Split first second)
open HayateProfileRecognition (identify)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

def rotation (p : Protocol16BlowupProfile) := (main false 1 0 162 (queries p)).early.length
def switching (p : Protocol16BlowupProfile) := (key 1 0 (queries p)).early.length

theorem offsets (p : Protocol16BlowupProfile) :
    rotation p = 19 ∧ switching p = 17 := ⟨rfl,rfl⟩

abbrev Positions := List (Input × ℕ)

variable (v : Version) (k : ℕ) (id : Digest) (header : Input)
    (positions : Positions) (rejected : List ℕ)

def order (p : Protocol16BlowupProfile) (start : ℕ) : Positions :=
  let a := (utf8 (name v k),0)
  let b := (utf8 (secondary v k),start)
  if direct v k then
    [a,(utf8 firstBorrow,rotation p),b,(utf8 lastBorrow,start + switching p)]
  else [a,b]

local notation "pre" => (decide (v = Version.prefixed))

def read : Option (Protocol16BlowupProfile × ℕ) :=
  (identify id header).bind fun p =>
    (switchStart pre k p rejected).bind fun start =>
      if 0 < start ∧ positions = order v k p start then some (p,start) else none

def Matches (p : Protocol16BlowupProfile) (start : ℕ) :=
  (HayateProfileHeader.start p id).input = header ∧
  Split (first pre k p) (second k p) rejected start ∧
  0 < start ∧ positions = order v k p start

theorem correct (p : Protocol16BlowupProfile) (start : ℕ) :
    read v k id header positions rejected = some (p,start) ↔
      Matches v k id header positions rejected p start := by
  simp only [read,Matches,Option.bind_eq_some_iff,
    HayateProfileRecognition.recognized,HayateRetryBoundary.switch]
  constructor
  · rintro ⟨q,h,j,r,last⟩
    split at last
    · next yes =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      exact ⟨h,r,yes⟩
    contradiction
  rintro ⟨h,r,ok⟩
  exact ⟨p,h,start,r,ite_eq_left ok⟩

theorem unique {p q : Protocol16BlowupProfile} {i j : ℕ}
    (a : Matches v k id header positions rejected p i)
    (b : Matches v k id header positions rejected q j) : p = q ∧ i = j :=
  Prod.mk.inj (Option.some.inj (((correct _ _ _ _ _ _ _ _).mpr a).symm.trans
    ((correct _ _ _ _ _ _ _ _).mpr b)))

end FormalProof4FHE.HasteBoots.HayateFixtureOrder
