module
public import FormalProof4FHE.HasteBoots.HayateHashInputs
import all Init.Data.String.Defs

@[expose] public section
/-!
# A finite byte domain without a role or tree identifier

The disjoint sum of the two classified subtypes is equivalent to
all byte strings up to the bound, including malformed strings.
The classified address has no additional caller-chosen tag.
-/
namespace FormalProof4FHE.HasteBoots.HayateByteDomain

open InputIndexedOracle (Byte Input)
open TranscriptFrame (encodeMany Frame Valid)
open HayateWire (Bounded contents)
open HayateDomains (challenge)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

def marked {n : ℕ} (x : Bounded n) := challenge (contents x)
abbrev D (n : ℕ) := {x : Bounded n // marked x}
abbrev X (n : ℕ) := {x : Bounded n // ¬ marked x}

def union (n : ℕ) : D n ⊕ X n ≃ Bounded n := Equiv.sumCompl marked

variable {n : ℕ}

def bytes (n : ℕ) : D n ⊕ X n ↪ Input :=
  (union n).toEmbedding.trans ⟨contents,HayateFramed.uniqueBytes⟩

def left (n : ℕ) : D n ↪ Input :=
  ⟨fun d => contents d.val,fun _ _ eq => Subtype.ext (HayateFramed.uniqueBytes eq)⟩

def right (n : ℕ) : X n ↪ Input :=
  ⟨fun x => contents x.val,fun _ _ eq => Subtype.ext (HayateFramed.uniqueBytes eq)⟩

theorem disjoint (d : D n) (x : X n) : left n d ≠ right n x :=
  fun eq => x.property (show challenge (right n x) from eq ▸
    (show challenge (left n d) from d.property))

def bounded (x : Input) (h : x.length ≤ n) : Bounded n :=
  ⟨⟨x.length,Nat.lt_succ_of_le h⟩,x.get⟩

def address (x : Input) (h : x.length ≤ n) := (union n).symm (bounded x h)

theorem exact (x : Input) (h : x.length ≤ n) : bytes n (address x h) = x := by
  change contents (union n ((union n).symm (bounded x h))) = x
  rw [Equiv.apply_symm_apply]
  exact List.ofFn_get x

theorem length (i : D n ⊕ X n) : (bytes n i).length ≤ n := by
  change (List.ofFn (union n i).2).length ≤ n
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ (union n i).1.isLt

theorem covers (x : Input) : (∃ i, bytes n i = x) ↔ x.length ≤ n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact length i
  exact fun h => ⟨address x h,exact x h⟩

theorem on_left (x : Input) :
    (∃ i, left n i = x) ↔ x.length ≤ n ∧ challenge x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨length (.inl i),i.property⟩
  rintro ⟨h,c⟩
  have eq : contents (bounded x h) = x := List.ofFn_get _
  exact ⟨⟨_,show marked (bounded x h) by unfold marked; rwa [eq]⟩,eq⟩

theorem on_right (x : Input) :
    (∃ i, right n i = x) ↔ x.length ≤ n ∧ ¬ challenge x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨length (.inr i),i.property⟩
  rintro ⟨h,c⟩
  have eq : contents (bounded x h) = x := List.ofFn_get _
  exact ⟨⟨_,show ¬ marked (bounded x h) by unfold marked; rwa [eq]⟩,eq⟩

instance : Nonempty (X n) :=
  let ok : ∃ i, right n i = [] := (on_right _).mpr ⟨Nat.zero_le _,fun h => by cases h.1⟩
  ⟨ok.choose⟩

theorem populated (h : 34 ≤ n) : Nonempty (D n) := by
  let xs : List Frame := [⟨0,[],[]⟩,⟨2,[],[]⟩]
  have dec := TranscriptFrame.decodeAll_encodeMany xs (by
    intro t mem
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> unfold Valid <;> decide)
  have yes : challenge (encodeMany xs) := by
    refine ⟨rfl,?_⟩
    rw [dec]
    decide +kernel
  obtain ⟨i,_⟩ := (on_left (n := n) (encodeMany xs)).mpr ⟨h,yes⟩
  exact ⟨i⟩

end
end FormalProof4FHE.HasteBoots.HayateByteDomain
