import FormalProof4FHE.LWE.GSWOneCircularLinesFamily

/-! # Counting distinct products on an adaptive path through a stored GSW key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Lines
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWStoredSecurityView GSWQuadraticPreimageGSW

variable {q n m h : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)

/-- A column contributes either no pair or one unordered pair of bit indices. -/
def products (n : ℕ) : Fin (errorCount g n p) → Finset (Finset (Fin n)) :=
  Fin.addCases (fun _ ↦ ∅) fun c ↦
    match (fullLayout g n).coordinate c with
    | none => ∅
    | some j => if j = encryptedIndex g c then ∅ else {{encryptedIndex g c, j}}

def seen (u : Fin h → Fin (errorCount g n p)) :=
  Finset.univ.biUnion fun j ↦ products g p n (u j)

def embed (k : ℕ) (i : Fin (prime k ^ 2)) :=
  Interaction.layout ((family k).size i)

theorem member (k : ℕ) (i : Fin (prime k ^ 2)) (x : Fin (dimension k))
    (hx : Avoid.inside (embed k i) x = true) : x ∈ line (fits k) i := by
  obtain ⟨t,rfl⟩ := (embed k i).surjective x
  cases t with
  | inl u =>
    have hh := (family k).size i
    exact Interaction.inside_sub hh
      (((Interaction.inside hh).orderIsoOfFin (Interaction.inside_card hh)) u).property
  | inr u => simp [Avoid.inside] at hx

theorem witness (k : ℕ) (i : Fin (prime k ^ 2)) (u : Fin (errorCount g (dimension k) p))
    (hu : Avoid.touches (embed k i) g p u = true) :
    ∃ B ∈ products g p (dimension k) u, B ⊆ line (fits k) i ∧
      ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
  revert hu
  refine Fin.addCases (m := p) (n := columns g (dimension k)) (fun _ ↦ ?_) (fun c ↦ ?_) u
  · simp [Avoid.touches]
  simp only [Avoid.touches, products, Fin.addCases_right]
  cases he : (fullLayout g (dimension k)).coordinate c with
  | none => simp
  | some j =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨hne,hx⟩,hy⟩
    rw [ite_eq_right hne]
    refine ⟨_,Finset.mem_singleton_self _,?_,encryptedIndex g c,by simp,j,by simp,hne.symm⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact member k i _ hx
    · exact member k i _ hy

theorem hits_le (k : ℕ) (u : Fin h → Fin (errorCount g (dimension k) p)) :
    (Avoid.hits g p (embed k) u).card ≤ (seen g p u).card := by
  have he (i : ↥(Avoid.hits g p (embed k) u)) :
      ∃ B ∈ seen g p u, B ⊆ line (fits k) i.val ∧ ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp i.property
    obtain ⟨B,hB,hc⟩ := witness g p k i.val (u j) (Finset.mem_filter.mp hij).2
    exact ⟨B,Finset.mem_biUnion.mpr ⟨j,hj,hB⟩,hc⟩
  choose f hf hw using he
  rw [← Fintype.card_coe, ← Fintype.card_coe (seen g p u)]
  refine Fintype.card_le_of_injective (fun i ↦ (⟨f i,hf i⟩ : ↥(seen g p u))) ?_
  intro i j hij
  have hb : f i = f j := congrArg Subtype.val hij
  obtain ⟨x,hx,y,hy,hne⟩ := (hw i).2
  exact Subtype.ext (unique (spec k).2.1.le (fits k) hne ((hw i).1 hx) ((hw i).1 hy)
    ((hw j).1 (hb ▸ hx)) ((hw j).1 (hb ▸ hy)))

theorem many (k : ℕ) : scale k ^ 5 < prime k ^ 2 :=
  (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (spec k).2.1 _)

theorem residual_path (k : ℕ) (u : Fin h → Fin (errorCount g (dimension k) p))
    (hu : Avoid.route g p (embed k) u = none) :
    scale k ^ 5 < (seen g p u).card := by
  have hh := hits_le g p k u
  rw [(Avoid.hit_all g p (embed k) u).mp hu] at hh
  exact (many k).trans_le hh

section Family
variable {steps : ℕ → ℕ} {C : ℕ → Type} [∀ k, Fintype (C k)]
  (coins : ∀ k, ProbComp (C k))
  (T : ∀ k, Challenge (native k) (dimension k) (publicSamples k) → C k →
    Sketch.Tree (Fin (count k)) (ZMod (modulus k)) (steps k))

local instance nonempty (k : ℕ) : NeZero (prime k ^ 2) :=
  ⟨(Nat.zero_le _ |>.trans_lt (many k)).ne'⟩

theorem circular_of_paths
    (hs : ∀ᶠ k in Filter.atTop, ∀ A c b,
      (seen (native k) (publicSamples k) (Sketch.Tree.path b (T k A c))).card ≤ scale k ^ 5)
    (hb : negligible (fun k ↦ ENNReal.ofReal (Avoid.cost embed coins T k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost (Avoid.observer coins T) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (Avoid.observer coins T k))) := by
  refine Avoid.circular_of_sparse embed coins T ((2 * (Polynomial.X + 1)^3)^2) ?_ ?_ hb hz
  · filter_upwards with k
    simpa [scale] using Nat.pow_le_pow_left (prime_bound k) 2
  filter_upwards [hs] with k hk
  intro A c b
  exact (hits_le _ _ k _).trans_lt ((hk A c b).trans_lt (many k))

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Lines
