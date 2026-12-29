module
public import FormalProof4FHE.HasteBoots.HayateRounds
public import FormalProof4FHE.HasteBoots.WhirJointList
public import FormalProof4FHE.HasteBoots.WhirOodBinding

@[expose] public section
/-!
# Separation by an out-of-domain challenge

Distinct members of a list give at least two ordered pairs whenever
they agree at the challenge. Counting both orders recovers the factor
one half in the stated bound, including when several pairs coincide.
The same argument works for bundles of arbitrary width. Each pair
needs just one differing polynomial, so no row-count factor is lost.
-/
namespace FormalProof4FHE.HasteBoots.HayateOod

open NativeFields HayateRounds WhirCounting WhirJointList
open LiftWhirAndGkr Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {V Y F : Type} {a β L r : ℕ} {agr : ℚ} [Field F] [Fintype F]

def ambiguous (good : V → Prop) (read : V → F → Y) (z : F) : Prop :=
  ∃ u v, good u ∧ good v ∧ u ≠ v ∧ read u z = read v z

theorem finite_book (good : V → Prop) (cap : ∀ s : Finset V, (∀ u ∈ s, good u) → s.card ≤ L) :
    ∃ s : Finset V, s.card ≤ L ∧ ∀ u, u ∈ s ↔ good u := by
  have h : {u | good u}.Finite := by
    by_contra inf
    obtain ⟨s,hs,size⟩ := Set.Infinite.exists_subset_card_eq inf (L+1)
    have := cap s (fun u hu => hs hu)
    omega
  exact ⟨h.toFinset, cap _ (by simp), by simp⟩

theorem pairs (good : V → Prop) (read : V → F → Y)
    (cap : ∀ s : Finset V, (∀ u ∈ s, good u) → s.card ≤ L)
    (sep : ∀ u v, good u → good v → u ≠ v →
      ∃ p q : F[X], p.natDegree < 2^a ∧ q.natDegree < 2^a ∧ p ≠ q ∧
        ∀ z, read u z = read v z → p.eval z = q.eval z) :
    2 * (univ.filter (ambiguous good read)).card ≤ 2^a * L^2 := by
  obtain ⟨s,sc,hs⟩ := finite_book good cap
  let B := univ.filter (ambiguous good read)
  let T := s ×ˢ s
  let test := fun (z : F) (i : V × V) => i.1 ≠ i.2 ∧ read i.1 z = read i.2 z
  have two (z : F) (hz : z ∈ B) : 2 ≤ (T.filter (test z)).card := by
    obtain ⟨u,v,hu,hv,ne,e⟩ := (mem_filter.mp hz).2
    have h1 := (hs u).mpr hu
    have h2 := (hs v).mpr hv
    have hne : (u,v) ≠ (v,u) := fun eq => ne (congrArg Prod.fst eq)
    have sub : {(u,v),(v,u)} ⊆ T.filter (test z) := by
      simp only [insert_subset_iff, singleton_subset_iff, T, mem_filter, mem_product, test]
      exact ⟨⟨⟨h1,h2⟩,ne,e⟩,⟨⟨h2,h1⟩,ne.symm,e.symm⟩⟩
    simpa [hne] using card_le_card sub
  have limit (i : V × V) (hi : i ∈ T) :
      (B.filter fun z => test z i).card ≤ 2^a := by
    by_cases ne : i.1 = i.2
    · simp [test, ne]
    have ⟨hu,hv⟩ := mem_product.mp hi
    obtain ⟨p,q,hp,hq,diff,agree⟩ := sep i.1 i.2 ((hs _).mp hu) ((hs _).mp hv) ne
    apply le_trans _ ((WhirOodBinding.ties_count a p q).trans (Nat.sub_le _ _))
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,hp,hq,diff,agree _ (mem_filter.mp hz).2.2⟩
  calc
    2 * B.card = ∑ _ ∈ B, 2 := by simp [mul_comm]
    _ ≤ ∑ z ∈ B, (T.filter (test z)).card := sum_le_sum two
    _ = ∑ i ∈ T, (B.filter fun z => test z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ T, 2^a := sum_le_sum limit
    _ = 2^a * s.card^2 := by simp [T, sq, mul_comm]
    _ ≤ _ := by gcongr

theorem probability (good : V → Prop) (read : V → F → Y)
    (cap : ∀ s : Finset V, (∀ u ∈ s, good u) → s.card ≤ bjListSize a β)
    (sep : ∀ u v, good u → good v → u ≠ v →
      ∃ p q : F[X], p.natDegree < 2^a ∧ q.natDegree < 2^a ∧ p ≠ q ∧
        ∀ z, read u z = read v z → p.eval z = q.eval z) :
    ((univ.filter (ambiguous good read)).card : ℚ) / Fintype.card F ≤
      epsBjOod a β (Fintype.card F) := by
  rw [epsBjOod, div_le_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc, mul_comm _ (2:ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairs good read cap sep) (by positivity)

variable [CharP F goldilocksModulus]
    (c : Checked (2^(a+β)) (2^a) agr) (xs : Fin (2^(a+β)) → F)

theorem scalar (ys : Fin (2^(a+β)) → F) (distinct : Function.Injective xs) :
    ((univ.filter (ambiguous (Close (2^a) c.cert.A xs ys) (fun p z => p.eval z))).card : ℚ) /
      Fintype.card F ≤ epsBjOod a β (Fintype.card F) := by
  apply probability _ _ (WhirTaylor.gold_list c.cert c.limit c.small xs ys distinct)
  exact fun p q hp hq ne => ⟨p,q,hp.1,hq.1,ne,fun _ e => e⟩

def evalRows (p : Fin r → F[X]) (z : F) : Fin r → F := fun i => (p i).eval z

theorem bundled (ys : Fin r → Fin (2^(a+β)) → F) (distinct : Function.Injective xs) :
    ((univ.filter (ambiguous (Common (2^a) c.cert.A xs ys) evalRows)).card : ℚ) /
      Fintype.card F ≤ epsBjLiftDeepZk a β 0 (Fintype.card F) := by
  change _ ≤ epsBjOod a β (Fintype.card F)
  apply probability _ _ (WhirJointList.bound c.cert c.limit c.small (by positivity) xs ys distinct)
  intro u v hu hv ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨u i,v i,hu.1 i,hv.1 i,hi,fun _ e => congrFun e i⟩

end
end FormalProof4FHE.HasteBoots.HayateOod
