module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Library

@[expose] public section
/-!
# Retrieving the concrete body from an observed method name

Overloaded names include their specialization. The registry is injective
on the in-range identifiers. An out-of-range identifier denotes the
default method and can be replaced with zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustIdentity

open HayateRustCalls HayateRustSource

set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def names := List.ofFn fun i : Fin HayateRustSource.count => (library i.val).name

theorem separate : names.Nodup := by decide +kernel

theorem unique : ∀ i j : Fin HayateRustSource.count,
    (library i.val).name = (library j.val).name → i = j := by
  intro i j eq
  have hi : i.val < names.length := by rw [names,List.length_ofFn]; exact i.isLt
  have hj : j.val < names.length := by rw [names,List.length_ofFn]; exact j.isLt
  apply Fin.ext
  apply (separate.getElem_inj (hi := hi) (hj := hj)).mp
  simpa only [names,List.getElem_ofFn] using eq

def canon (i : Nat) : Fin HayateRustSource.count :=
  if h : i < HayateRustSource.count then ⟨i,h⟩ else ⟨0,by decide +kernel⟩

theorem indexed (i : Nat) : library i = library (canon i).val := by
  unfold canon
  split
  · rfl
  next h =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [hk,Nat.add_comm]
    rfl

theorem resolve {i j : Nat} (h : (library i).name = (library j).name) :
    library i = library j := by
  have eq := unique (canon i) (canon j) (by rwa [← indexed,← indexed])
  exact (indexed i).trans (by rw [eq,← indexed])

end FormalProof4FHE.HasteBoots.HayateRustIdentity
