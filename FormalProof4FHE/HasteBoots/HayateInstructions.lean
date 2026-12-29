module
public import FormalProof4FHE.HasteBoots.HayateFollow

@[expose] public section
/-!
# Resolving a delayed phase label

The first part of the instruction decodes public data from
recorded hashes. Its continuation uses the actual database for
the words of the committed trees. Only the first part must
succeed on the named log.
-/
namespace FormalProof4FHE.HasteBoots.HayateInstructions

open HayateFollow (Decoder follow constant)
open HayateDatabase (Probe)
open WhirMultiProof (Cache Collision)
open WhirCacheAgreement (Extends)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

abbrev links := 2^38
abbrev words := 3*2^38
abbrev Label (A : Type) := Probe (Option A) words
abbrev Request (A : Type) := Decoder (Label A) links

variable {A : Type} {old final : Cache}

def run (d : Request A) : Probe (Option A) (2^40) :=
  (follow d.toProbe (fun u => u.getD (constant words none))).weaken (by decide)

def direct (p : Label A) : Request A :=
  (Decoder.pure p).widen (by decide)

def Match (old : Cache) (p : Probe (Option A) (2^40)) (label : Label A) :=
  ∃ (d : Request A) (z : Label A), p.read = (run d).read ∧
    d.read old = some z ∧ z.read = label.read

theorem literal {p : Probe (Option A) (2^40)} {label : Label A} (h : p.read = label.read) :
    Match old p label := ⟨direct label,label,h,rfl,rfl⟩

theorem decoded {d : Request A} {z label : Label A}
    (ok : d.read old = some z) (name : z.read = label.read) : Match old (run d) label :=
  ⟨d,z,rfl,ok,name⟩

theorem same {p : Probe (Option A) (2^40)} {label : Label A}
    (h : Match old p label) (le : Extends old final) (free : ¬ Collision final) :
    p.read final = label.read final := by
  obtain ⟨d,z,rfl',yes,eq⟩ := h
  rw [rfl',← eq]
  change ((d.read final).getD (constant words none)).read final = z.read final
  rw [d.keeps le free yes]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateInstructions
