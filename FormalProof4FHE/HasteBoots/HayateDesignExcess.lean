module
public import FormalProof4FHE.HasteBoots.HayateDesignDirection
public import FormalProof4FHE.HasteBoots.HayateProjectionLists
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! List decoding from the design inequality of Guruswami and Zheng,
Lemma 4.1. The induction retains the excess of the retained part. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable (F : Type) [Field F] {V I : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
variable [Fintype I]

def excess (s : Finset V) (hits : I → Finset V) :=
  ∑ i, ((s ∩ hits i).card - 1)

def load (s : Finset V) (hits : I → Finset V) :=
  ∑ i, dim F (s ∩ hits i)

theorem partition {s u : Finset V} (sub : u ⊆ s)
    (out : ∀ x ∈ s \ u, ∀ y ∈ u, x - y ∉ dir F u) (hits : I → Finset V) :
    excess s hits + load F u hits ≤ excess u hits + excess (s \ u) hits + load F s hits := by
  unfold excess load
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have sub' : u ∩ hits i ⊆ s ∩ hits i := inter_subset_inter_right sub
  have eq : (s \ u) ∩ hits i = (s ∩ hits i) \ (u ∩ hits i) := by ext; simp; tauto
  have le := card_le_card sub'
  have size := card_sdiff_of_subset sub'
  rw [eq]
  have lo : dim F (u ∩ hits i) ≤ dim F (s ∩ hits i) :=
    Submodule.finrank_mono (mono F sub')
  by_cases sm : (u ∩ hits i).card = 0
  · omega
  by_cases big : ((s ∩ hits i) \ (u ∩ hits i)).card = 0
  · omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero big)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero sm)
  have lt : dir F (u ∩ hits i) < dir F (s ∩ hits i) := by
    obtain ⟨xs,xu⟩ := mem_sdiff.mp hx
    refine ⟨mono F sub',fun h => out x ?_ y (mem_inter.mp hy).1 ?_⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp xs).1,fun a => xu (mem_inter.mpr ⟨a,(mem_inter.mp xs).2⟩)⟩
    · exact mono F inter_subset_left (h (difference F xs (sub' hy)))
  have more : dim F (u ∩ hits i) < dim F (s ∩ hits i) :=
    Submodule.finrank_lt_finrank_of_lt lt
  omega

def design (hits : I → Finset V) (t w : ℕ) :=
  ∀ s : Finset V, 1 < s.card → s.card ≤ w+1 → load F s hits < dim F s * t

theorem control {hits : I → Finset V} {t w : ℕ} (h : design F hits t w)
    (s : Finset V) (small : s.card ≤ w+1) :
    excess s hits + dim F s * t ≤ (s.card - 1) * t + load F s hits ∧
    (1 < s.card → excess s hits < (s.card-1)*t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases one : s.card ≤ 1
    · have e : excess s hits = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le
        ((card_le_card inter_subset_left).trans one)
      simp [e,zero_dim F one,not_lt.mpr one]
    have large := Nat.lt_of_not_ge one
    obtain ⟨u,sub,ne,rank,out⟩ := split F large
    have card := card_lt_card sub
    have rem : s \ u ⊂ s := by
      obtain ⟨y,hy⟩ := ne
      exact ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs (sub.1 hy))).2 hy⟩
    have cs := card_lt_card rem
    have l := (ih u sub (by omega)).1
    have r := ih (s \ u) rem (by omega)
    have r' : excess (s \ u) hits ≤ ((s \ u).card-1)*t := by
      by_cases d : 1 < (s \ u).card
      · exact (r.2 d).le
      have z : excess (s \ u) hits = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le
        ((card_le_card inter_subset_left).trans (not_lt.mp d))
      simp [z]
    have count : (s.card - 1)*t = (u.card-1)*t + ((s \ u).card-1)*t + t := by
      have size := card_sdiff_of_subset sub.1
      have := card_pos.mpr ne
      rw [← Nat.add_mul, ← Nat.succ_mul]
      congr 1
      omega
    have join := partition F sub.1 out hits
    have strict := h s large small
    rw [count,rank,Nat.succ_mul]
    rw [rank,Nat.succ_mul] at strict
    omega

variable [Fintype V]

def agreeing {Y : Type} (enc : I → V → Y) (y : I → Y) (i : I) :=
  univ.filter fun v => enc i v = y i

theorem decoding {Y : Type} (enc : I → V → Y)
    {A t w : ℕ} (pos : 0 < w) (amount : Fintype.card I + w*t ≤ (w+1)*A)
    (good : ∀ y, design F (agreeing enc y) t w) :
    HayateOrbit.lists univ enc A w := by
  intro y s agree
  by_contra! big
  obtain ⟨u,us,size⟩ := exists_subset_card_eq (show w+1 ≤ s.card from big)
  have count : (w+1)*A ≤ ∑ i, (u ∩ agreeing enc y i).card := by
    let p := fun v i => enc i v = y i
    have eq : (∑ v ∈ u, (univ.filter (p v)).card) =
        ∑ i, (u ∩ agreeing enc y i).card := by
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := u) (t := univ) p).trans (sum_congr rfl ?_)
      intro i _
      congr 1
      ext v
      simp [bipartiteBelow,p,agreeing]
    rw [← eq,← size,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v hv => agree v (us hv)
  have close : (∑ i, (u ∩ agreeing enc y i).card) ≤
      Fintype.card I + excess u (agreeing enc y) := by
    unfold excess
    rw [← card_univ,card_eq_sum_ones,← sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  have bound := (control F (good y) u size.le).2 (by omega)
  rw [size,Nat.add_sub_cancel] at bound
  omega

end
end FormalProof4FHE.HasteBoots.HayateDesign
