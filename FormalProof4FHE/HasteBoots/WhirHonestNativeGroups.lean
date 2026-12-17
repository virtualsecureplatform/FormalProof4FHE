module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRegistry

@[expose] public section
/-! The 41 BR tables occupy three ordered trees. The witness, evaluation
key and flag trees have 23, 16 and 2 slots respectively. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroups
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main tree witnessRows evaluationKey flags)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirTableSlots (key count slot members Valid)
noncomputable section

def tag (i : Fin 41) : Fin 3 := if i.val < 23 then 0 else if i.val < 39 then 1 else 2
def start (j : Fin 3) : ℕ := ![0,23,39] j
def width (j : Fin 3) : ℕ := ![23,16,2] j

theorem bounds (i : Fin 41) :
    start (tag i) ≤ i.val ∧ i.val < start (tag i) + width (tag i) := by
  revert i
  decide

theorem space (j : Fin 3) : start j + width j ≤ 41 := by revert j; decide

def atSlot (j : Fin 3) (k : Fin (width j)) : Fin 41 :=
  ⟨start j + k.val,(Nat.add_lt_add_left k.isLt _).trans_le (space j)⟩

theorem located (j : Fin 3) (k : Fin (width j)) : tag (atSlot j k) = j := by
  revert j
  decide

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
local notation "T" => main t x y w lc

def roots : Fin 3 → Digest :=
  ![tree w lc (witnessRows t x y),tree w lc (evaluationKey t),tree w lc (flags t x y)]

theorem fields (i : Fin 41) :
    ((T).desc i).tree = roots t x y w lc (tag i) ∧
    count T i = width (tag i) ∧ slot T i = i.val - start (tag i) := by
  unfold count slot main WhirHonestNativeRegistry.group tag
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl,rfl⟩

theorem shared (distinct : Function.Injective (roots t x y w lc)) (i j : Fin 41) :
    key T i = key T j ↔ tag i = tag j := by
  have eq (k : Fin 41) : key T k = .inr (roots t x y w lc (tag k)) := by
    have h := fields t x y w lc k
    have many : ∀ l, width l ≠ 1 := by decide
    rw [key,h.2.1,ite_eq_right (many _),h.1]
  rw [eq,eq,Sum.inr.injEq,distinct.eq_iff]

theorem valid (distinct : Function.Injective (roots t x y w lc)) : Valid T (2^39) := by
  have eq := fields t x y w lc
  have group := shared t x y w lc distinct
  have same (i j : Fin 41) (h : key T i = key T j) (hs : slot T i = slot T j) : i = j := by
    have he := (group i j).mp h
    have a := (bounds i).1
    have b := (bounds j).1
    rw [(eq i).2.2,(eq j).2.2,he] at hs
    rw [he] at a
    exact Fin.ext (by omega)
  refine ⟨by decide,WhirHonestNativeRegistry.left.sizes,?_,?_,same,?_⟩
  · intro i
    rw [(eq i).2.1,(eq i).2.2]
    have := bounds i
    omega
  · intro i j h
    rw [(eq i).2.1,(eq j).2.1,(group i j).mp h]
  · intro i
    have e : members T i = Finset.univ.image (atSlot (tag i)) := by
      ext j
      simp only [members,Finset.mem_filter,Finset.mem_univ,true_and,group,
        Finset.mem_image]
      constructor
      · intro h
        have hj := bounds j
        rw [h] at hj
        exact ⟨⟨j.val - start (tag i),by omega⟩,Fin.ext (Nat.add_sub_of_le hj.1)⟩
      · rintro ⟨k,rfl⟩
        exact located _ _
    have inj : Function.Injective (atSlot (tag i)) :=
      fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    rw [e,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,(eq i).2.1]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroups
