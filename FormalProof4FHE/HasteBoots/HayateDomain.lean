module
public import FormalProof4FHE.HasteBoots.HayateCompact

@[expose] public section
/-!
# Finite oracle domains for native Merkle trees

The oracle keys are the hash inputs themselves. If two constructions
use the very same bytes they use the same key. The domain may be the
union of the required inputs with any other finite set of strings.
-/
namespace FormalProof4FHE.HasteBoots.HayateDomain

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Pair node)
open HayateLeaves (Codec)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

variable {P X : Type} (e : Codec P) (b : ℕ)

def keys : Set Input :=
  Set.range (fun z : Fin (2^b) × P => e.encode z.1 z.2) ∪
  Set.range (fun z : Fin (b+1) × Fin (2^b) × Pair => node z.1 z.2.1 z.2.2)

theorem finite [Finite P] : (keys e b).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

abbrev Domain := ↥(keys e b)

instance [Finite P] : Fintype (Domain e b) := (finite e b).fintype

def bytes : Domain e b ↪ Input := ⟨Subtype.val,Subtype.val_injective⟩

structure Placement (enc : X ↪ Input) where
  key : Input → X
  correct : ∀ a ∈ keys e b, enc (key a) = a

variable {b} {e} (enc : X ↪ Input)

def place (covers : keys e b ⊆ Set.range enc) : Placement e b enc :=
  letI : Nonempty X := ⟨(covers (Or.inl
    ⟨(⟨0,by positivity⟩,e.fallback),rfl⟩)).choose⟩
  { key := Function.invFun enc
    correct := fun _ ha => Function.invFun_eq (covers ha) }

def canonical (e : Codec P) (b : ℕ) : Placement e b (bytes e b) :=
  place _ (fun a ha => ⟨⟨a,ha⟩,rfl⟩)

variable {enc} (p : Placement e b enc)

theorem Placement.leaf (i : Fin (2^b)) (m : P) :
    enc (p.key (e.encode i.val m)) = e.encode i.val m :=
  p.correct _ (Or.inl ⟨(i,m),rfl⟩)

theorem Placement.branch (i : Fin (2^b)) {h : ℕ} (hh : h ≤ b) (v : Pair) :
    enc (p.key (node h (i.val / 2^h) v)) = node h (i.val / 2^h) v :=
  p.correct _ (Or.inr ⟨(⟨h,by omega⟩,⟨_,(Nat.div_le_self i.val _).trans_lt i.isLt⟩,v),rfl⟩)

end
end FormalProof4FHE.HasteBoots.HayateDomain
