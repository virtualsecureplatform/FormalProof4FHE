module
public import FormalProof4FHE.HasteBoots.HayateGeometryBindings

@[expose] public section
/-!
# Extracting all lookup identifiers from the parent

A public occurrence for each slot suffices to assemble a candidate
manifest. Check it against every record, including repeated slots.
Default words are used only in the candidate and cannot make a
missing or malformed record pass.
-/
namespace FormalProof4FHE.HasteBoots.HayateManifestRead

open HayateHistory (Page)
open HayateLookupRead (Manifest bound record ordered Declared)
open HayateLookupRequests (Spec main key)
open HayateLookupManifest (Sent Covers)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {s j n offset : ℕ} {spec : Fin j → Spec s} {z : Page}

structure Position (spec : Fin j → Spec s) (x : Fin s) where
  job : Fin j
  column : Fin ((spec job).table.degree+1)
  slot : (spec job).slots column = x

/-- The indices depend only on the public specification. -/
def position (all : Covers spec) (x : Fin s) : Position spec x :=
  ⟨(all x).choose,(all x).choose_spec.choose,(all x).choose_spec.choose_spec⟩

def cell (all : Covers spec) (offset : ℕ) (z : Page) (x : Fin s) :
    Option (Digest × Digest × Digest) :=
  let p := position all x
  (record z (offset+p.job.val)).bind fun t =>
    (t.2.2.2.val[p.column.val]?).map fun a => (t.2.2.1,a)

theorem found (all : Covers spec) {m : Manifest s} (sent : Sent spec n offset z m) (x : Fin s) :
    cell all offset z x = some (m.helper,m.source,m.roots x) := by
  let p := position all x
  simp only [cell]
  rw [sent p.job]
  simp only [Option.bind_some]
  rw [ordered _ _ _ p.column,p.slot]
  rfl

def candidate (pos : 0 < s) (all : Covers spec) (offset : ℕ) (z : Page) : Manifest s :=
  let row x := (cell all offset z x).getD (0,0,0)
  let first := row ⟨0,pos⟩
  ⟨first.1,first.2.1,fun x => (row x).2.2⟩

theorem exact_candidate (pos : 0 < s) (all : Covers spec) {m : Manifest s}
    (sent : Sent spec n offset z m) : candidate pos all offset z = m := by
  simp only [candidate,found all sent,Option.getD_some]

def read (pos : 0 < s) (all : Covers spec) (n offset : ℕ) (z : Page) : Option (Manifest s) :=
  let m := candidate pos all offset z
  if Sent spec n offset z m then some m else none

theorem decoded (pos : 0 < s) (all : Covers spec) (m : Manifest s) :
    read pos all n offset z = some m ↔ Sent spec n offset z m := by
  constructor
  · simp only [read]
    split
    · next ok =>
        intro eq
        exact Option.some.inj eq ▸ ok
    · simp
  intro ok
  simp only [read,exact_candidate pos all ok,ok,ite_true]

theorem complete (pos : 0 < s) (all : Covers spec) {h : j < 2^64} {slot i : ℕ}
    (ok : Declared spec h n slot offset z i) :
    read pos all n offset z = some (candidate pos all offset z) := by
  obtain ⟨m,h⟩ := ok.same
  rw [exact_candidate pos all h,decoded]
  exact h

def rotation := candidate (by decide) HayateLookupManifest.rotation 0
def switching := candidate (by decide) HayateLookupManifest.switching 18

theorem main_sent {m : Manifest 18} (sent : Sent main n 0 z m) : rotation z = m :=
  exact_candidate _ _ sent

theorem key_sent {m : Manifest 25} (sent : Sent key n 18 z m) : switching z = m :=
  exact_candidate _ _ sent

end
end FormalProof4FHE.HasteBoots.HayateManifestRead
