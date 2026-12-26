module
public import FormalProof4FHE.TFHE.PBSFringeWideBranchAC
public import FormalProof4FHE.TFHE.PBSFringeCap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low)
open FanIn (here smaller)
open Chronology (graph)

/-!
# LF 7-category charge, vertex peel, telescoping total, and global cap (`≤ 253 / 2^e`)

Combines:
1. `chargeLF`: sums the 7 LF categories (`loop0`, `r1`, `case3`, `case4`, `case5`, `r3`, `r3_loop`)
   over all nonempty `u ⊆ high s a` with `(u.erase (a, a)).card ≤ 3`, bounded by `lfWideVertexCost`.
2. `peelWide`: combines `abnormalWide` + `chargeAC` + `chargeLF` at the top vertex `a`.
3. `totalWide` / `cappedWide`: dual telescoping of `balance` (`≤ 245`) and `lfWidePotential` (`≤ 8`)
   for `35 ≤ e`, `b + 5 * e ≤ 3201`, `b + 8 * e ≤ 3368`, yielding `budgetWide s (253 * (1 / 2^e))`.
4. `smallerWide`, `incrementWide`, `boundedWide`: single-gate recursion with cap `min len 253`.
-/

private theorem card_with_loop_le {α : Type*} [DecidableEq α] (H : Finset α) (x : α) (k : ℕ) :
    ((H.powerset.filter (fun u => x ∈ u ∧ (u.erase x).card = k)).card : ℕ) ≤ Nat.choose H.card k := by
  let S := H.powerset.filter (fun u => x ∈ u ∧ (u.erase x).card = k)
  have hinj : Set.InjOn (fun u : Finset α => u.erase x) S := by
    intro u hu v hv heq
    dsimp only at heq
    have hux : x ∈ u := (Finset.mem_filter.mp hu).2.1
    have hvx : x ∈ v := (Finset.mem_filter.mp hv).2.1
    rw [← Finset.insert_erase hux, ← Finset.insert_erase hvx, heq]
  have hsub : S.image (fun u => u.erase x) ⊆ H.powersetCard k := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
    have huf := Finset.mem_filter.mp hu
    exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x u).trans (Finset.mem_powerset.mp huf.1), huf.2.2⟩
  calc S.card = (S.image (fun u => u.erase x)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (H.powersetCard k).card := Finset.card_le_card hsub
    _ = Nat.choose H.card k := Finset.card_powersetCard k H

private theorem card_without_loop_le {α : Type*} [DecidableEq α] (H : Finset α) (x : α) (k : ℕ) :
    ((H.powerset.filter (fun u => x ∉ u ∧ (u.erase x).card = k)).card : ℕ) ≤ Nat.choose H.card k := by
  let S := H.powerset.filter (fun u => x ∉ u ∧ (u.erase x).card = k)
  have hsub : S ⊆ H.powersetCard k := by
    intro u hu
    have huf := Finset.mem_filter.mp hu
    rw [Finset.erase_eq_of_notMem huf.2.1] at huf
    exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp huf.1, huf.2.2⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard k H)

private theorem card_loop_only_le {α : Type*} [DecidableEq α] (H : Finset α) (x : α) :
    ((H.powerset.filter (fun u => u.Nonempty ∧ (u.erase x).card = 0)).card : ℕ) ≤ 1 := by
  let S := H.powerset.filter (fun u => u.Nonempty ∧ (u.erase x).card = 0)
  have hsub : S ⊆ {({x} : Finset α)} := by
    intro u hu
    have huf := Finset.mem_filter.mp hu
    have hempty : u.erase x = ∅ := Finset.card_eq_zero.mp huf.2.2
    have hmem : x ∈ u := by
      rcases huf.2.1 with ⟨y, hy⟩
      by_contra hnx
      have : y ∈ u.erase x := Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), hy⟩
      rw [hempty] at this; exact Finset.notMem_empty y this
    have hu_eq : u = {x} := by
      rw [← Finset.insert_erase hmem, hempty]; rfl
    exact Finset.mem_singleton.mpr hu_eq
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Extract a single neighbor `b < a` from a 1-element set of edges at vertex `a` without `(a, a)`. -/
private theorem extract_one_lt {u : Finset Op} {a : ℕ}
    (h1 : u.card = 1) (hd : ∀ p ∈ u, p.1 = a) (hord : orderedEdges u) (hno : (a, a) ∉ u) :
    ∃ b : ℕ, b < a ∧ u = {(a, b)} := by
  rcases Finset.card_eq_one.mp h1 with ⟨p, rfl⟩
  have hp1 : p.1 = a := hd p (Finset.mem_singleton_self p)
  have hple : p.2 ≤ p.1 := hord p (Finset.mem_singleton_self p)
  have hpne : p ≠ (a, a) := fun h => hno (h ▸ Finset.mem_singleton_self p)
  have hp2 : p.2 < a := by
    have : p.2 ≠ a := fun h => hpne (Prod.ext hp1 h)
    omega
  exact ⟨p.2, hp2, by rw [show p = (a, p.2) from Prod.ext hp1 rfl]⟩

/-- Extract sorted `c < b < a` from a 2-element set of edges at vertex `a` without `(a, a)`. -/
private theorem extract_two_lt {u : Finset Op} {a : ℕ}
    (h2 : u.card = 2) (hd : ∀ p ∈ u, p.1 = a) (hord : orderedEdges u) (hno : (a, a) ∉ u) :
    ∃ b c : ℕ, b < a ∧ c < b ∧ u = {(a, b), (a, c)} := by
  rcases Finset.card_eq_two.mp h2 with ⟨p, q, hpq, rfl⟩
  have hp1 : p.1 = a := hd p (by simp)
  have hq1 : q.1 = a := hd q (by simp)
  have hp2 : p.2 < a := by
    have hle := hord p (by simp); have hne : p ≠ (a, a) := fun h => hno (by simp [h])
    have : p.2 ≠ a := fun h => hne (Prod.ext hp1 h)
    omega
  have hq2 : q.2 < a := by
    have hle := hord q (by simp); have hne : q ≠ (a, a) := fun h => hno (by simp [h])
    have : q.2 ≠ a := fun h => hne (Prod.ext hq1 h)
    omega
  have hne2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext (hp1.trans hq1.symm) h)
  have hpeq : p = (a, p.2) := Prod.ext hp1 rfl
  have hqeq : q = (a, q.2) := Prod.ext hq1 rfl
  by_cases hlt : q.2 < p.2
  · exact ⟨p.2, q.2, hp2, hlt, by rw [← hpeq, ← hqeq]⟩
  · exact ⟨q.2, p.2, hq2, by omega, by rw [← hpeq, ← hqeq, Finset.pair_comm]⟩

/-- Extract sorted `d < c < b < a` from a 3-element set of edges at vertex `a` without `(a, a)`. -/
private theorem extract_three_lt {u : Finset Op} {a : ℕ}
    (h3 : u.card = 3) (hd : ∀ p ∈ u, p.1 = a) (hord : orderedEdges u) (hno : (a, a) ∉ u) :
    ∃ b c d : ℕ, b < a ∧ c < b ∧ d < c ∧ u = {(a, b), (a, c), (a, d)} := by
  rcases Finset.card_eq_three.mp h3 with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hp1 : p.1 = a := hd p (by simp)
  have hq1 : q.1 = a := hd q (by simp)
  have hr1 : r.1 = a := hd r (by simp)
  have hp2 : p.2 < a := by
    have := hord p (by simp); have hne : p ≠ (a, a) := fun h => hno (by simp [h])
    have : p.2 ≠ a := fun h => hne (Prod.ext hp1 h); omega
  have hq2 : q.2 < a := by
    have := hord q (by simp); have hne : q ≠ (a, a) := fun h => hno (by simp [h])
    have : q.2 ≠ a := fun h => hne (Prod.ext hq1 h); omega
  have hr2 : r.2 < a := by
    have := hord r (by simp); have hne : r ≠ (a, a) := fun h => hno (by simp [h])
    have : r.2 ≠ a := fun h => hne (Prod.ext hr1 h); omega
  have hne_pq : p.2 ≠ q.2 := fun h => hpq (Prod.ext (hp1.trans hq1.symm) h)
  have hne_pr : p.2 ≠ r.2 := fun h => hpr (Prod.ext (hp1.trans hr1.symm) h)
  have hne_qr : q.2 ≠ r.2 := fun h => hqr (Prod.ext (hq1.trans hr1.symm) h)
  have hpeq : p = (a, p.2) := Prod.ext hp1 rfl
  have hqeq : q = (a, q.2) := Prod.ext hq1 rfl
  have hreq : r = (a, r.2) := Prod.ext hr1 rfl
  have htri : ∀ x y z : ℕ,
      ({(a, x), (a, y), (a, z)} : Finset Op) = {(a, x), (a, y), (a, z)} := fun _ _ _ => rfl
  -- Pick the unique descending permutation of `(p.2, q.2, r.2)`
  rcases lt_or_gt_of_ne hne_pq with hlt1 | hgt1
  · rcases lt_or_gt_of_ne hne_qr with hlt2 | hgt2
    · refine ⟨r.2, q.2, p.2, hr2, hlt2, hlt1, ?_⟩
      rw [hpeq, hqeq, hreq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne hne_pr with hlt3 | hgt3
      · refine ⟨q.2, r.2, p.2, hq2, hgt2, hlt3, ?_⟩
        rw [hpeq, hqeq, hreq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨q.2, p.2, r.2, hq2, hlt1, hgt3, ?_⟩
        rw [hpeq, hqeq, hreq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rcases lt_or_gt_of_ne hne_pr with hlt2 | hgt2
    · refine ⟨r.2, p.2, q.2, hr2, hlt2, hgt1, ?_⟩
      rw [hpeq, hqeq, hreq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne hne_qr with hlt3 | hgt3
      · refine ⟨p.2, r.2, q.2, hp2, hgt2, hlt3, ?_⟩
        rw [hpeq, hqeq, hreq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨p.2, q.2, r.2, hp2, hgt1, hgt3, ?_⟩
        rw [hpeq, hqeq, hreq]

/-- Sum of all 7 Legendre-Fenchel categories (`(u.erase (a, a)).card ≤ 3`) at vertex `a`. -/
theorem chargeLF {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (s : Finset Op) (a : ℕ)
    (hs : orderedEdges s) (hv : preparedWide v s) :
    (𝔼 R, 𝔼 z, flag (∃ u ⊆ high s a, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ v.ok R z a ∧
      edgesum u (v.get R z) ∈ Grouped.targets (low s a) (v.get R z))) ≤
      lfWideVertexCost (low s a).card (high s a).card := by
  let H := high s a
  let w := low s a
  let ev (u : Finset Op) (R : RingTape) (z : ρ) : Prop :=
    v.ok R z a ∧ edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z)
  let C0 := H.powerset.filter (fun u => u.Nonempty ∧ (u.erase (a, a)).card = 0)
  let C1 := H.powerset.filter (fun u => (a, a) ∉ u ∧ (u.erase (a, a)).card = 1)
  let C3 := H.powerset.filter (fun u => (a, a) ∈ u ∧ (u.erase (a, a)).card = 1)
  let C4 := H.powerset.filter (fun u => (a, a) ∉ u ∧ (u.erase (a, a)).card = 2)
  let C5 := H.powerset.filter (fun u => (a, a) ∈ u ∧ (u.erase (a, a)).card = 2)
  let C6 := H.powerset.filter (fun u => (a, a) ∉ u ∧ (u.erase (a, a)).card = 3)
  let C7 := H.powerset.filter (fun u => (a, a) ∈ u ∧ (u.erase (a, a)).card = 3)
  have hunion :
      (𝔼 R, 𝔼 z, flag (∃ u ⊆ H, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ ev u R z)) ≤
      (∑ u ∈ C0, 𝔼 R, 𝔼 z, flag (ev u R z)) + (∑ u ∈ C1, 𝔼 R, 𝔼 z, flag (ev u R z)) +
      (∑ u ∈ C3, 𝔼 R, 𝔼 z, flag (ev u R z)) + (∑ u ∈ C4, 𝔼 R, 𝔼 z, flag (ev u R z)) +
      (∑ u ∈ C6, 𝔼 R, 𝔼 z, flag (ev u R z)) + (∑ u ∈ C5, 𝔼 R, 𝔼 z, flag (ev u R z)) +
      (∑ u ∈ C7, 𝔼 R, 𝔼 z, flag (ev u R z)) := by
    have hpt : ∀ R z,
        flag (∃ u ⊆ H, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ ev u R z) ≤
        (∑ u ∈ C0, flag (ev u R z)) + (∑ u ∈ C1, flag (ev u R z)) +
        (∑ u ∈ C3, flag (ev u R z)) + (∑ u ∈ C4, flag (ev u R z)) +
        (∑ u ∈ C6, flag (ev u R z)) + (∑ u ∈ C5, flag (ev u R z)) +
        (∑ u ∈ C7, flag (ev u R z)) := by
      intro R z
      have hnn : ∀ S : Finset (Finset Op), 0 ≤ ∑ x ∈ S, flag (ev x R z) :=
        fun S => Finset.sum_nonneg fun _ _ => flag_nonneg _
      by_cases h : ∃ u ⊆ H, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ ev u R z
      · rw [flag_true h]
        rcases h with ⟨u, huH, hne, hle3, hev⟩
        have hmem_pow : u ∈ H.powerset := Finset.mem_powerset.mpr huH
        have hone : ∀ S : Finset (Finset Op), u ∈ S → (1 : ℝ) ≤ ∑ x ∈ S, flag (ev x R z) := by
          intro S hS; rw [← flag_true hev]
          exact Finset.single_le_sum (f := fun x => flag (ev x R z)) (fun _ _ => flag_nonneg _) hS
        have h0 := hnn C0; have h1 := hnn C1; have h3 := hnn C3; have h4 := hnn C4
        have h5 := hnn C5; have h6 := hnn C6; have h7 := hnn C7
        rcases (by omega : (u.erase (a, a)).card = 0 ∨ (u.erase (a, a)).card = 1 ∨
            (u.erase (a, a)).card = 2 ∨ (u.erase (a, a)).card = 3) with hc0 | hc1 | hc2 | hc3
        · have := hone C0 (Finset.mem_filter.mpr ⟨hmem_pow, hne, hc0⟩); linarith
        · by_cases hlp : (a, a) ∈ u
          · have := hone C3 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc1⟩); linarith
          · have := hone C1 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc1⟩); linarith
        · by_cases hlp : (a, a) ∈ u
          · have := hone C5 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc2⟩); linarith
          · have := hone C4 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc2⟩); linarith
        · by_cases hlp : (a, a) ∈ u
          · have := hone C7 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc3⟩); linarith
          · have := hone C6 (Finset.mem_filter.mpr ⟨hmem_pow, hlp, hc3⟩); linarith
      · rw [flag_false h]
        have h0 := hnn C0; have h1 := hnn C1; have h3 := hnn C3; have h4 := hnn C4
        have h5 := hnn C5; have h6 := hnn C6; have h7 := hnn C7
        linarith
    refine (Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => hpt R z).trans_eq ?_
    simp only [Finset.expect_add_distrib, Finset.expect_sum_comm]
  have hw_ord : orderedEdges w := fun p hp => hs p (Finset.mem_filter.mp hp).1
  have hw_lt : ∀ p ∈ w, p.1 < a := fun p hp => (Finset.mem_filter.mp hp).2
  have hready_of : ∀ p ∈ H, Seam.ready v p.1 ∧ Seam.ready v p.2 := fun p hp =>
    let hr := hv p (Finset.mem_filter.mp hp).1; ⟨hr.1.toReady, hr.2.toReady⟩
  have hord_sub : ∀ {u : Finset Op}, u ⊆ H → orderedEdges u ∧ (∀ p ∈ u, p.1 = a) := fun hu =>
    ⟨fun p hp => hs p (Finset.mem_filter.mp (hu hp)).1, fun p hp => (Finset.mem_filter.mp (hu hp)).2⟩
  -- 1. `C0` (`{(a, a)}`)
  have hC0 : (∑ u ∈ C0, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1198 / 1024 : ℝ) ^ 394) := by
    have heach : ∀ u ∈ C0, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1198 / 1024 : ℝ) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have hempty : u.erase (a, a) = ∅ := Finset.card_eq_zero.mp huf.2.2
      have hmem : (a, a) ∈ u := by
        rcases huf.2.1 with ⟨y, hy⟩
        by_contra hnx
        have : y ∈ u.erase (a, a) := Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ hy), hy⟩
        rw [hempty] at this; exact Finset.notMem_empty y this
      have hu_eq : u = {(a, a)} := by rw [← Finset.insert_erase hmem, hempty]; rfl
      have ha : Seam.ready v a := (hready_of (a, a) (huH hmem)).1
      simpa only [ev, hu_eq] using branch_loop0 v a w hw_ord hw_lt ha
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (C0.card : ℝ) ≤ 1 := by exact_mod_cast card_loop_only_le H (a, a)
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (one_mul _)
  -- 2. `C1` (`{(a, b)}`)
  have hC1 : (∑ u ∈ C1, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      (H.card : ℝ) * (2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1111 / 1024 : ℝ) ^ 394)) := by
    have heach : ∀ u ∈ C1, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 10 * Real.sqrt ((3 / 4 : ℝ) ^ (5516 - w.card) * (1111 / 1024 : ℝ) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub huH
      have h1 : u.card = 1 := by rw [Finset.erase_eq_of_notMem huf.2.1] at huf; exact huf.2.2
      obtain ⟨b, hba, rfl⟩ := extract_one_lt h1 hd hord huf.2.1
      have ha : Seam.ready v a := (hready_of (a, b) (huH (by simp))).1
      exact branch_r1 v a b w hba hw_ord hw_lt ha
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (C1.card : ℝ) ≤ (H.card : ℝ) := by
      have h := card_without_loop_le H (a, a) 1; rw [Nat.choose_one_right] at h; exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  -- 3. `C3` (`{(a, b), (a, a)}`)
  have hC3 : (∑ u ∈ C3, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      (H.card : ℝ) * (2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) *
        ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394)) := by
    have heach : ∀ u ∈ C3, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) * ((1285 / 1024 : ℝ) * (120 / 100 : ℝ) ^ 3) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub ((Finset.erase_subset (a, a) u).trans huH)
      obtain ⟨b, hba, heq⟩ := extract_one_lt huf.2.2 hd hord (Finset.notMem_erase (a, a) u)
      have hu_eq : u = {(a, b), (a, a)} := by
        rw [← Finset.insert_erase huf.2.1, heq, Finset.pair_comm]
      have ha : Seam.ready v a := (hready_of (a, a) (huH huf.2.1)).1
      simpa only [ev, hu_eq] using branch_case3 v a b w hba hw_ord hw_lt ha
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (C3.card : ℝ) ≤ (H.card : ℝ) := by
      have h := card_with_loop_le H (a, a) 1; rw [Nat.choose_one_right] at h; exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  -- 4. `C4` (`{(a, b), (a, c)}`)
  have hC4 : (∑ u ∈ C4, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      ((Nat.choose H.card 2 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394)) := by
    have heach : ∀ u ∈ C4, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub huH
      have h2 : u.card = 2 := by rw [Finset.erase_eq_of_notMem huf.2.1] at huf; exact huf.2.2
      obtain ⟨b, c, hba, hcb, rfl⟩ := extract_two_lt h2 hd hord huf.2.1
      have ⟨ha, hb⟩ := hready_of (a, b) (huH (by simp))
      exact branch_case4 v a b c w hba hcb hw_ord hw_lt ha hb
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_without_loop_le H (a, a) 2) (by positivity)
  -- 5. `C5` (`{(a, b), (a, c), (a, a)}`)
  have hC5 : (∑ u ∈ C5, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      ((Nat.choose H.card 2 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394)) := by
    have heach : ∀ u ∈ C5, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 20 * Real.sqrt ((qrt (1 / 2)) ^ (5516 - w.card) * (235 / 100 : ℝ) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub ((Finset.erase_subset (a, a) u).trans huH)
      obtain ⟨b, c, hba, hcb, heq⟩ := extract_two_lt huf.2.2 hd hord (Finset.notMem_erase (a, a) u)
      have hu_eq : u = {(a, b), (a, c), (a, a)} := by
        rw [← Finset.insert_erase huf.2.1, heq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hmem_ab : (a, b) ∈ H := huH (by rw [hu_eq]; simp)
      have ⟨ha, hb⟩ := hready_of (a, b) hmem_ab
      simpa only [ev, hu_eq] using branch_case5 v a b c hba hcb w hw_ord hw_lt ha hb
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_with_loop_le H (a, a) 2) (by positivity)
  -- 6. `C6` (`{(a, b), (a, c), (a, d)}`)
  have hC6 : (∑ u ∈ C6, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      ((Nat.choose H.card 3 : ℕ) : ℝ) * (2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) *
        ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394)) := by
    have heach : ∀ u ∈ C6, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 10 * Real.sqrt ((4 / 5 : ℝ) ^ (5516 - w.card) * ((1285 / 1024 : ℝ) * (135 / 100 : ℝ) ^ 3) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub huH
      have h3 : u.card = 3 := by rw [Finset.erase_eq_of_notMem huf.2.1] at huf; exact huf.2.2
      obtain ⟨b, c, d, hba, hcb, hdc, rfl⟩ := extract_three_lt h3 hd hord huf.2.1
      have ha : Seam.ready v a := (hready_of (a, b) (huH (by simp))).1
      exact branch_r3 v a b c d w hba (lt_trans hcb hba) (lt_trans (lt_trans hdc hcb) hba)
        (by omega) (by omega) (by omega) hw_ord hw_lt ha
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_without_loop_le H (a, a) 3) (by positivity)
  -- 7. `C7` (`{(a, b), (a, c), (a, d), (a, a)}`)
  have hC7 : (∑ u ∈ C7, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤
      ((Nat.choose H.card 3 : ℕ) : ℝ) * (2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - w.card) *
        (Real.sqrt 40) ^ 394)) := by
    have heach : ∀ u ∈ C7, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        2 ^ 20 * Real.sqrt ((Real.sqrt (1 / 2)) ^ (5516 - w.card) * (Real.sqrt 40) ^ 394) := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huH := Finset.mem_powerset.mp huf.1
      have ⟨hord, hd⟩ := hord_sub ((Finset.erase_subset (a, a) u).trans huH)
      obtain ⟨b, c, d, hba, hcb, hdc, heq⟩ := extract_three_lt huf.2.2 hd hord (Finset.notMem_erase (a, a) u)
      have hu_eq : u = {(a, b), (a, c), (a, d), (a, a)} := by
        rw [← Finset.insert_erase huf.2.1, heq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hmem_ab : (a, b) ∈ H := huH (by rw [hu_eq]; simp)
      have ⟨ha, hb⟩ := hready_of (a, b) hmem_ab
      simpa only [ev, hu_eq] using branch_r3_loop v a b c d hba hcb hdc w hw_ord hw_lt ha hb
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_with_loop_le H (a, a) 3) (by positivity)
  unfold lfWideVertexCost lfVertexCost
  linarith

/-- Single-vertex peel combining `abnormalWide`, `chargeAC`, and `chargeLF`. -/
theorem peelWide {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (s : Finset Op) (a i k : ℕ)
    (hs : orderedEdges s) (hl : lastAt s a) (hv : preparedWide v s)
    (h4 : (low s a).card + 2 * (high s a).card + 3 * i + 2 * k ≤ 3269)
    (h5 : (low s a).card + 2 * (high s a).card + 4 * i + 2 * k ≤ 3350)
    (h6 : (low s a).card + 2 * (high s a).card + 5 * i + 2 * k ≤ 3432) :
    Grouped.cost v s ≤ Grouped.cost v (low s a) +
      ((high s a).card * ((1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ i)) +
        1 / (2 : ℝ) ^ k + lfWideVertexCost (low s a).card (high s a).card) := by
  let H := high s a
  let w := low s a
  have hab := abnormalWide v s a i hv
  have hac := chargeAC v s a i k hs hv h4 h5 h6
  have hlf := chargeLF v s a hs hv
  have hsplit : Grouped.cost v s ≤ Grouped.cost v w +
      (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ ¬regularWide v H a i R z)) +
      (𝔼 R, 𝔼 z, flag (regularWide v H a i R z ∧
        ∃ u ⊆ H, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
          edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))) +
      (𝔼 R, 𝔼 z, flag (∃ u ⊆ H, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ v.ok R z a ∧
        edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))) := by
    unfold Grouped.cost
    simp only [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => ?_
    by_cases he : Grouped.event v s R z
    · rw [flag_true he]
      have h0 := flag_nonneg (Grouped.event v w R z)
      have h1 := flag_nonneg (v.ok R z a ∧ ¬regularWide v H a i R z)
      have h2 := flag_nonneg (regularWide v H a i R z ∧
        ∃ u ⊆ H, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
          edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))
      have h3 := flag_nonneg (∃ u ⊆ H, u.Nonempty ∧ (u.erase (a, a)).card ≤ 3 ∧ v.ok R z a ∧
        edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))
      rcases Grouped.split s a v hl R z he with hlow | ⟨u, huH, hne, hok, hmem⟩
      · rw [flag_true hlow]; linarith
      · by_cases hle3 : (u.erase (a, a)).card ≤ 3
        · have hlf_ev : ∃ u' ⊆ H, u'.Nonempty ∧ (u'.erase (a, a)).card ≤ 3 ∧ v.ok R z a ∧
              edgesum u' (v.get R z) ∈ Grouped.targets w (v.get R z) := ⟨u, huH, hne, hle3, hok, hmem⟩
          rw [flag_true hlf_ev]; linarith
        · by_cases hreg : regularWide v H a i R z
          · have hac_ev : regularWide v H a i R z ∧
                ∃ u' ⊆ H, 4 ≤ (u'.erase (a, a)).card ∧ v.ok R z a ∧
                  edgesum u' (v.get R z) ∈ Grouped.targets w (v.get R z) :=
              ⟨hreg, u, huH, by omega, hok, hmem⟩
            rw [flag_true hac_ev]; linarith
          · have hab_ev : v.ok R z a ∧ ¬regularWide v H a i R z := ⟨hok, hreg⟩
            rw [flag_true hab_ev]; linarith
    · rw [flag_false he]
      exact add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)
  linarith

/-- Dual telescoping total (`balance` + `lfWidePotential`) over all vertex groups of `s`. -/
theorem totalWide {b e : ℕ} (s : Finset Op) (hs : orderedEdges s) (h : FanIn.regular s b)
    (he : 35 ≤ e) (h5 : b + 5 * e ≤ 3201) (h8 : b + 8 * e ≤ 3368) :
    budgetWide s (((balance b : ℝ) - balance (b - s.card)) / (512 * 2 ^ e) +
      (lfWidePotential b b - lfWidePotential b (b - s.card))) := by
  intro ρ _ _ v hv
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hc : s.Nonempty
    · obtain ⟨p, hp, hl⟩ := Finset.exists_max_image s Prod.fst hc
      have hx : lastAt s p.1 := hl
      have hn : (high s p.1).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hq : low s p.1 ⊆ s := Finset.filter_subset _ _
      have hu : low s p.1 ⊂ s :=
        Finset.ssubset_iff_of_subset hq |>.mpr ⟨p, hp, by simp [Grouped.low]⟩
      have hr := ih _ hu (fun q h => hs q (hq h)) (smaller s _ h hq) (fun q h => hv q (hq h))
      have ho := here s h p.1 hx hn
      have hd := Grouped.partition s p.1 hx
      have hpos : 0 < (high s p.1).card := Finset.card_pos.mpr hn
      obtain ⟨i, k, _, hi_top, hik, hpay⟩ := split_fee (e := e) (x := b - s.card) he hpos (by omega)
      have hpeel := peelWide v s p.1 i k hs hx hv (by omega) (by omega) (by omega)
      have hlf_step : lfWideVertexCost (low s p.1).card (high s p.1).card ≤
          lfWidePotential b (b - (low s p.1).card) - lfWidePotential b (b - s.card) := by
        have hstep := lfWideVertexCost_le_potential_diff (b := b) (x := b - s.card) (d := (high s p.1).card)
          hpos (by omega) (by omega)
        have heq1 : b - s.card + (high s p.1).card = b - (low s p.1).card := by omega
        have heq2 : b - (b - s.card + (high s p.1).card) = (low s p.1).card := by omega
        rwa [heq2, heq1] at hstep
      have ha := accumulate (b - s.card) (high s p.1).card
      rw [show b - s.card + (high s p.1).card = b - (low s p.1).card by omega] at ha hpay
      have hbal : ((balance b : ℝ) - balance (b - (low s p.1).card)) / (512 * 2 ^ e) +
          ((high s p.1).card : ℝ) * tariff (b - (low s p.1).card) / (512 * 2 ^ e) ≤
          ((balance b : ℝ) - balance (b - s.card)) / (512 * 2 ^ e) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have ha' : (balance (b - s.card) : ℝ) +
            ((high s p.1).card : ℝ) * (tariff (b - (low s p.1).card) : ℝ) ≤
            (balance (b - (low s p.1).card) : ℝ) := by exact_mod_cast ha
        linarith only [ha']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hc]
      simpa only [Finset.card_empty, tsub_zero, sub_self, zero_div, add_zero, Slope.reserve,
        Nat.cast_zero, zero_mul] using Slope.empty v 0

/-- Global budget cap `253 / 2^e` (`245` from tariff balance + `8` from 7-category LF potential). -/
theorem cappedWide {b e : ℕ} (s : Finset Op) (hs : orderedEdges s) (h : FanIn.regular s b)
    (he : 35 ≤ e) (h5 : b + 5 * e ≤ 3201) (h8 : b + 8 * e ≤ 3368) (hb : s.card < b) :
    budgetWide s (253 * (1 / (2 : ℝ) ^ e)) := by
  intro ρ _ _ v hv
  refine (totalWide s hs h he h5 h8 v hv).trans ?_
  have hu := (monotone (show b ≤ 3030 by omega)).trans ceiling
  have hl := monotone (show 1 ≤ b - s.card by omega)
  have hc : (balance b : ℝ) ≤ balance (b - s.card) + (245 : ℝ) * 512 := by
    exact_mod_cast (show balance b ≤ balance (b - s.card) + 245 * 512 by omega)
  have hpart1 : ((balance b : ℝ) - balance (b - s.card)) / (512 * 2 ^ e) ≤ 245 * (1 / (2 : ℝ) ^ e) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 245 * (1 / (2 : ℝ) ^ e) * (512 * (2 : ℝ) ^ e) = (245 : ℝ) * 512 := by field_simp
    linarith
  have hpart2 : lfWidePotential b b - lfWidePotential b (b - s.card) ≤ 8 * (1 / (2 : ℝ) ^ e) := by
    have htop := lfWidePotential_le_eight (b := b) (e := e) (x := b) he h8
    have hnn := lfWidePotential_nonneg b (b - s.card)
    linarith
  linarith

section RecursionWide
variable {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n + 1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

theorem smallerWide {e : ℕ} (h : (graph n os).Nodup) (hr : FanIn.regular G (os.length + 1))
    (he : 35 ≤ e) (h5 : os.length + 5 * e ≤ 3200) (h8 : os.length + 8 * e ≤ 3367) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ 253 * (1 / (2 : ℝ) ^ e) := by
  have hh : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h, Chronology.graph_length]
  exact rankWide t bits rows os h (by positivity)
    (cappedWide G (FanIn.order os n) hr he (by omega) (by omega) (by omega))

theorem incrementWide {c : ℝ} {e : ℕ} (H : Charge.Fee d c) (he : 35 ≤ e)
    (h5 : (o :: os).length + 5 * e ≤ 3200) (h8 : (o :: os).length + 8 * e ≤ 3367) :
    (F) (o :: os) ≤ (F) os + c + 253 * (1 / (2 : ℝ) ^ e) := by
  obtain ⟨hc, hu, hg⟩ := Rooted.properties n (o :: os) [0]
  refine Rooted.incrementWith bits t d rows os o H (by positivity) ?_
  exact smallerWide bits t rows _ hc.2.1 (Rooted.regular _ _ _ hu) he (by omega) (by omega)

theorem boundedWide {c : ℝ} {e m : ℕ} (H : Charge.Fee d c) (he : 35 ≤ e)
    (h5 : (o :: os).length + 5 * e ≤ 3200) (h8 : (o :: os).length + 8 * e ≤ 3367)
    (hk : min (o :: os).length 253 ≤ m) :
    (F) (o :: os) ≤ (F) os + c + m * (1 / (2 : ℝ) ^ e) := by
  by_cases h253 : 253 ≤ m
  · exact (incrementWide bits t d rows os o H he h5 h8).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h253) (by positivity)))
  · have hlen : (o :: os).length ≤ m := by omega
    have hfringe : (o :: os).length + 3 * e ≤ 2652 := by omega
    exact (Fringe.prefix_cost bits t d rows os o H he hfringe).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)))

end RecursionWide

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
