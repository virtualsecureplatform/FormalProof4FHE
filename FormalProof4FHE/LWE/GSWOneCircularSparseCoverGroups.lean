import FormalProof4FHE.LWE.GSWOneCircularSparseCoverCount

/-! # Pruning the blocks to obtain a common list of independent sets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseCover

open Tangent.Clique.Direct.Reorder.Block
open NativeLibrary (Free edge_count spoiled)
open Finset

/-! ## Pruning a block by whole groups -/

section

variable {n m t : ℕ}
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)

local notation "Part" => Finset (Fin (2*t))
local notation "Grid" A:arg => (Fin (2*t) × Fin m) ≃ ↥A

noncomputable def take (A : Block) (e : Grid A) (P : Part) : Block :=
  (P ×ˢ univ).map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A)))

theorem take_card (A : Block) (e : Grid A) (P : Part) :
    (take A e P).card = P.card * m := by
  rw [take,card_map,card_product,card_univ,Fintype.card_fin]

theorem member (A : Block) (e : Grid A) (P : Part) (i : Fin n)
    (hi : i ∈ take A e P) : ∃ h : i ∈ A, (e.symm ⟨i,h⟩).1 ∈ P := by
  obtain ⟨x,hx,he⟩ := mem_map.mp hi
  change (e x).val = i at he
  subst i
  refine ⟨(e x).property,?_⟩
  rw [Subtype.coe_eta,e.symm_apply_apply]
  exact (mem_product.mp hx).1

/-- Removing one group per internal edge suffices. It is enough to
remove the group of the first endpoint, wherever the second lies. -/
theorem prune (A : Block) (e : Grid A) (G : Graph) (hg : (hits A G).card ≤ t) :
    ∃ P : Part, t ≤ P.card ∧ Free (take A e P) G := by
  let point (u : ↥(hits A G)) : ↥A :=
    ⟨(Half.pair u.val).1,(mem_filter.mp u.property).2.1⟩
  let bad := (hits A G).attach.image (fun u ↦ (e.symm (point u)).1)
  have hb : bad.card ≤ t := card_image_le.trans (card_attach.le.trans hg)
  refine ⟨badᶜ,by rw [card_compl,Fintype.card_fin]; omega,?_⟩
  intro u hu hi hj
  obtain ⟨hl,hp⟩ := member A e _ _ hi
  obtain ⟨hr,_⟩ := member A e _ _ hj
  have h : u ∈ hits A G := mem_filter.mpr ⟨hu,hl,hr⟩
  exact (mem_compl.mp hp) (mem_image.mpr ⟨⟨u,h⟩,mem_attach _ _,rfl⟩)

end

/-! ## A list covering graphs with logarithmically many expected conflicts -/

section

variable {n d t : ℕ}
local notation "Graph" => Finset (Triangle.Index n)
local notation "Block" => Finset (Fin n)

def size (d t : ℕ) := 2*t*(d/t+1)
def last (n t : ℕ) := (n.choose 2+1)*2^(2*t) - 1

theorem length (n t : ℕ) : last n t + 1 = (n.choose 2+1)*2^(2*t) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

theorem size_min (d : ℕ) (ht : 0 < t) : 2 ≤ size d t := by
  unfold size
  exact le_trans (show 2 ≤ 2*t by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem size_max (ht : t ≤ d) : size d t ≤ 4*d := by
  rw [size,mul_assoc,mul_add,mul_one]
  have := Nat.mul_div_le d t
  omega

local notation "Part" => Finset (Fin (2*t))
local notation "Old" => Fin (n.choose 2+1)
local notation "New" => Fin (last n t+1)

theorem library (ht : 0 < t) (hn : size d t ≤ n) :
    ∃ L : New → Block, (∀ i, d ≤ (L i).card) ∧
      ∀ G : Graph, Few (size d t) t G → ∃ i, Free (L i) G := by
  obtain ⟨A,ha,hc⟩ := coarse (size_min _ ht) hn t
  let E (i : Old) : Fin (2*t) × Fin (d/t+1) ≃ ↥(A i) :=
    finProdFinEquiv.trans (Finset.equivFinOfCardEq (ha i)).symm
  let J : Old × Part ≃ New := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fin,length])
  let sub (p : Old × Part) := if t ≤ p.2.card then take (A p.1) (E p.1) p.2 else A p.1
  have hd := Nat.lt_mul_div_succ d ht
  refine ⟨fun a ↦ sub (J.symm a),fun i ↦ ?_,?_⟩
  · change d ≤ (sub (J.symm i)).card
    unfold sub
    split
    next h => rw [take_card]; exact hd.le.trans (Nat.mul_le_mul_right _ h)
    rw [ha,size,mul_assoc]
    omega
  intro G hg
  obtain ⟨i,hi⟩ := hc G hg
  obtain ⟨P,hp,he⟩ := prune (A i) (E i) G hi
  refine ⟨J (i,P),?_⟩
  change Free (sub (J.symm (J (i,P)))) G
  rw [J.symm_apply_apply]
  simpa only [sub,hp,ite_true] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseCover
