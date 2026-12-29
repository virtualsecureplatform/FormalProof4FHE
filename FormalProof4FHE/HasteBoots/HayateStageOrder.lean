module
public import FormalProof4FHE.HasteBoots.HayateLocations

@[expose] public section
/-!
# Ordered PQ128 openings

A request records the table numbers in order, the number of
queries per table and whether the stage uses a transform.
Protocol 16 at one gate coalesces equal lookup commitments.
All other paths keep each slot, including repeated table numbers
across different stages.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageOrder

open HayateLocations (Version)

structure Request where
  tables : List ℕ
  queries : ℕ
  transform : Bool
  deriving DecidableEq, Repr

def block (start len : ℕ) : List ℕ := (List.range len).map (start + ·)

def across {α : Type} (k : ℕ) (f : ℕ → List α) := (List.range k).flatMap f

def grouped (k stride start len : ℕ) :=
  across k fun g => block (stride*g+start) len

def shared (k : ℕ) := if k = 1 then 1 else 6

def direct : Version → ℕ → Bool
  | .fused, k => k == 1
  | .prefixed, _ => false

abbrev Same := ℕ → ℕ → Bool

/-- In the direct layout the used sources appear in increasing table order. -/
def selected (solo : Bool) (same : Same) (l : List ℕ) :=
  if solo then l.filter fun i => !(l.any fun j => decide (j < i) && same j i) else l

def sources (k stride digits first len : ℕ) :=
  across k fun g => block (stride*g) digits ++ block (stride*g+first) len

def width : Version → ℕ
  | .fused => 20
  | .prefixed => 19

def parts (v : Version) (k : ℕ) :=
  sources k (width v) 16 (if direct v k then 34 else width v - 2) 2

def fusedGate (g : ℕ) : List Request :=
  let base := 20*g
  [⟨[base+17],14,false⟩, ⟨[base+16],2,false⟩, ⟨[base+17],1,true⟩,
   ⟨block base 8,1,true⟩, ⟨block (base+8) 8,1,true⟩]

def rest : Version → ℕ → List Request
  | .fused,k => across k fusedGate
  | .prefixed,k =>
    [⟨grouped k 19 16 1,10,true⟩, ⟨grouped k 19 0 8,1,true⟩,
     ⟨grouped k 19 8 8,1,true⟩, ⟨grouped k 19 16 1,1,false⟩]

def rotation (v : Version) (k : ℕ) (same : Same) : List Request :=
  ⟨grouped k (width v) 0 17,shared k,true⟩ ::
  ⟨block (if direct v k then 18 else width v*k) 16,shared k,false⟩ ::
  ⟨selected (direct v k) same (parts v k),1,false⟩ :: rest v k

def keyParts (v : Version) (k : ℕ) :=
  sources k 26 13 (if direct v k then 27 else 14) 12

def switching (v : Version) (k : ℕ) (same : Same) : List Request :=
  (across k fun g => [⟨block (26*g) 13,1,false⟩]) ++
  [⟨grouped k 26 0 14,shared k,true⟩,
   ⟨block (if direct v k then 14 else 26*k) 13,shared k,false⟩,
   ⟨selected (direct v k) same (keyParts v k),1,false⟩] ++
  (across k fun g => [⟨[26*g+13],1,false⟩])

end FormalProof4FHE.HasteBoots.HayateStageOrder
