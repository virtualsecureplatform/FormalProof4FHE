module
public import FormalProof4FHE.HasteBoots.HayateCommitted
public import FormalProof4FHE.HasteBoots.HayateReadout

@[expose] public section
/-!
# Interpreting all openings on the terminal database

Replace the old caches of all base and extension trees, leaving
the commitments, descriptor data, raw values and compact paths
unchanged. The received words are exactly the ones returned by
the simultaneous probe. There is no time-of-commitment snapshot.
-/
namespace FormalProof4FHE.HasteBoots.HayateTerminal

open WhirMultiProof (Cache Collision)
open HayateInitial (Source)
open HayateSuffix (Layer)
open HayateAuthenticated (Main Key)
open HayateReadout (Rotation Switch packets)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable {prof : Protocol16BlowupProfile} {r g k b : ℕ} {lift : Bool}
    (d : Cache) (m : Main prof r) (v : Key prof g)

def source (s : Source lift b r) : Source lift b r := { s with old := fun _ => d }

def blocks {s : Source lift b r} (p : s.Proof) : (source d s).Proof :=
  ⟨p.desc,p.valid,p.values,p.paths⟩

def layer (t : Layer k) : Layer k := { t with tree := { t.tree with old := d } }

def first : Main prof r :=
  ⟨source d m.source,blocks d m.blocks,m.size,m.batch,m.replies,m.inner,m.y,
    { m.tail with
      first := layer d m.tail.first
      second := layer d m.tail.second
      third := layer d m.tail.third }⟩

def second : Key prof g :=
  ⟨source d v.source,blocks d v.blocks,v.size,v.batch,v.y,
    { v.tail with first := layer d v.tail.first,second := layer d v.tail.second }⟩

def rotation : Rotation prof r :=
  ((first d m).source.rows,
    (HayateSuffix.access m.inner prof true 1 (first d m).tail.first).frozen,
    (HayateSuffix.access m.inner prof true 2 (first d m).tail.second).frozen,
    (HayateSuffix.access m.inner prof true 3 (first d m).tail.third).frozen)

def switching : Switch prof g :=
  ((second d v).source.rows,
    (HayateSuffix.access v.source.layout.ctx prof false 1 (second d v).tail.first).frozen,
    (HayateSuffix.access v.source.layout.ctx prof false 2 (second d v).tail.second).frozen)

theorem readout (size : r ≤ 138*1024+192) (small : g ≤ 1024) :
    (packets m v size small).read d = (rotation d m,switching d v) := rfl

variable (free : ¬ Collision d)
include free

theorem base (s : Source lift b r) : ¬ (source d s).loss d := by
  rintro ⟨i,h|⟨_,_,_,yes,no⟩⟩
  · exact free h
  exact no yes

theorem later (a : Layer k) (h : ℕ) : ¬ (layer d a).tree.changed h d := by
  rintro (h|⟨_,_,_,yes,no⟩)
  · exact free h
  exact no yes

theorem rotation_safe : ¬ (first d m).loss d :=
  not_or.mpr ⟨base d free m.source,not_or.mpr ⟨later d free m.tail.first _,
    not_or.mpr ⟨later d free m.tail.second _,later d free m.tail.third _⟩⟩⟩

theorem switching_safe : ¬ (second d v).loss d :=
  not_or.mpr ⟨base d free v.source,not_or.mpr
    ⟨later d free v.tail.first _,later d free v.tail.second _⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateTerminal
