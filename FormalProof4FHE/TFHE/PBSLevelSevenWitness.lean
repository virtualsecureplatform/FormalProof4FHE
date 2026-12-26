module
public import FormalProof4FHE.TFHE.PBSLevelSevenMenu
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (places)

theorem sum_ofFn_eq : ∀ {m : ℕ} (v : Fin m → C) (f : C → ℕ),
    (∑ j : Fin m, f (v j)) = ((List.ofFn v).map f).sum
  | 0, _, _ => by simp
  | m + 1, v, f => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.map_cons, List.sum_cons,
      sum_ofFn_eq (fun j : Fin m => v j.succ) f]

theorem map_sum_eq_zero {L : List C} {f : C → ℕ} (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem map_sum_le_length (L : List C) {f : C → ℕ} (h : ∀ x, f x ≤ 1) :
    (L.map f).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x
    omega

theorem dichotomy {n K : ℕ} (q : Tuple n) (a : C) (v : Fin n → C)
    (g65 : Fin 65 → Fin 65 → Bool) (M : ℕ) (b : ℝ)
    (masks : Fin K → ℕ) (t : CoverTree K)
    (hsym : ∀ x y : C, g65 (fold x) (fold y) = g65 (fold y) (fold x))
    (hirr : ∀ x : C, g65 (fold x) (fold x) = false)
    (hgM : ∀ x y : C, g65 (fold x) (fold y) = true → paths (row 4 1 ++ row 8 x ++ row 8 y) 0 ≤ M)
    (hcost : PhaseSum.cost (1/2^5415) (Fintype.card Z) 40 (M^2758) ≤ b)
    (htree : verifyTree g65 masks t (fun _ => false) (fun _ => true) = true)
    (hone : ∀ idx : Fin K, outsideMask (masks idx) 1 = 0)
    (ha : odd a) (hv : ∀ j, q j = point (a * v j)) (hc : 24 ≤ (places q (point a)).card) :
    OrderBand.passes q b ∨
      ∃ idx : Fin K, (∑ j : Fin n, outsideMask (masks idx) (v j)) ≤ 63 := by
  let g : C → C → Bool := fun x y => g65 (fold x) (fold y)
  let L0 := (List.ofFn v).tail
  have h16 : 16 ≤ L0.count 1 := copies_one q a v ha hv hc
  let L1 := dropVal 16 1 L0
  have hp1 : (List.replicate 16 1 ++ L1).Perm L0 := dropVal_perm h16
  let res := greedyMatch g L1
  let ps := res.1
  let us := res.2
  have hp2 : (flatPairs ps ++ us).Perm L1 := greedyMatch_perm g L1
  have hp_all : (List.replicate 16 1 ++ (flatPairs ps ++ us)).Perm L0 :=
    (hp2.append_left (List.replicate 16 1)).trans hp1
  by_cases hlen : 32 ≤ ps.length
  · left
    let P1 := ps.take 16
    let P2 := (ps.drop 16).take 16
    have hP1 : P1.length = 16 := by simp [P1]; omega
    have hP2 : P2.length = 16 := by simp [P2]; omega
    let LV := List.replicate 8 (1 : C) ++ flatPairs P1
    let LW := List.replicate 8 (1 : C) ++ flatPairs P2
    have hLV : LV.length = 40 := by simp [LV, flatPairs_length, hP1]
    have hLW : LW.length = 40 := by simp [LW, flatPairs_length, hP2]
    let V0 : Fin 40 → C := fun i => LV[i.val]'(by rw [hLV]; exact i.isLt)
    let W0 : Fin 40 → C := fun i => LW[i.val]'(by rw [hLW]; exact i.isLt)
    have hV0 : List.ofFn V0 = LV :=
      List.ext_getElem (by rw [List.length_ofFn, hLV]) fun i _ _ => by rw [List.getElem_ofFn]
    have hW0 : List.ofFn W0 = LW :=
      List.ext_getElem (by rw [List.length_ofFn, hLW]) fun i _ _ => by rw [List.getElem_ofFn]
    let V : Fin 40 → Z := input V0 a
    let W : Fin 40 → Z := input W0 a
    have hgood := greedyMatch_good g L1
    have hfibV : ShuffleSum.fibres (Letters.letter ∘ V) M := by
      refine transfer V0 a ha (bound V0 fun z => ?_)
      rw [hV0]
      exact pair_three z P1 hP1 fun p hp => hgM p.1 p.2 (hgood p (List.mem_of_mem_take hp))
    have hfibW : ShuffleSum.fibres (Letters.letter ∘ W) M := by
      refine transfer W0 a ha (bound W0 fun z => ?_)
      rw [hW0]
      exact pair_three z P2 hP2 fun p hp =>
        hgM p.1 p.2 (hgood p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
    have hsub_pairs : (flatPairs P1 ++ flatPairs P2).Sublist (flatPairs ps ++ us) := by
      rw [←flatPairs_append]
      have hcat : P1 ++ P2 = ps.take 32 := by
        dsimp only [P1, P2]
        rw [←List.take_add]
      rw [hcat]
      have hpre : flatPairs (ps.take 32) ++ flatPairs (ps.drop 32) = flatPairs ps := by
        rw [←flatPairs_append, List.take_append_drop]
      have hs1 : (flatPairs (ps.take 32)).Sublist (flatPairs ps) := by
        rw [←hpre]
        exact List.sublist_append_left _ _
      exact hs1.trans (List.sublist_append_left _ _)
    have hperm_vw : (LV ++ LW).Perm (List.replicate 16 1 ++ (flatPairs P1 ++ flatPairs P2)) := by
      dsimp only [LV, LW]
      have h16_rep : List.replicate 8 (1 : C) ++ List.replicate 8 (1 : C) = List.replicate 16 1 := by
        rw [←List.replicate_add]
      exact (cross _ _ _ _).trans (by rw [h16_rep])
    have hsub_c : (LV ++ LW).Subperm L0 :=
      hperm_vw.subperm.trans
        (((List.Sublist.refl (List.replicate 16 (1 : C))).append hsub_pairs).subperm.trans
          hp_all.subperm)
    let fa : C → Z := fun x => point (a * x)
    have hmap_V : List.ofFn V = LV.map fa := by
      have hm := List.map_ofFn (g := fa) (f := V0)
      rw [hV0] at hm
      exact hm.symm
    have hmap_W : List.ofFn W = LW.map fa := by
      have hm := List.map_ofFn (g := fa) (f := W0)
      rw [hW0] at hm
      exact hm.symm
    have hmap_L0 : L0.map fa = (List.ofFn q).tail := by
      dsimp only [L0]
      rw [List.map_tail, List.map_ofFn]
      refine congrArg List.tail (congrArg List.ofFn ?_)
      funext j
      exact (hv j).symm
    have hsub_z : (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail := by
      rw [hmap_V, hmap_W, ←List.map_append, ←hmap_L0]
      obtain ⟨l, hpl, hsl⟩ := hsub_c
      exact ⟨l.map fa, hpl.map fa, hsl.map fa⟩
    exact ⟨40, M, V, W, by decide, hsub_z, hfibV, hfibW, hcost⟩
  · right
    have hind : ∀ x ∈ us, ∀ y ∈ us, g65 (fold x) (fold y) = false :=
      greedyMatch_indep g hsym hirr L1
    obtain ⟨idx, hidx⟩ := cover_indep_list t htree us hind
    refine ⟨idx, ?_⟩
    let out := outsideMask (masks idx)
    have hout_le : ∀ x : C, out x ≤ 1 := fun x => by
      dsimp only [out, outsideMask]
      split <;> decide
    rw [sum_ofFn_eq v out]
    cases hfn : List.ofFn v with
    | nil => simp
    | cons x0 tl =>
      have htl : tl = L0 := by simp [L0, hfn]
      rw [List.map_cons, List.sum_cons, htl, ←(hp_all.map out).sum_eq]
      simp only [List.map_append, List.sum_append]
      have hr0 : ((List.replicate 16 (1 : C)).map out).sum = 0 :=
        map_sum_eq_zero fun x hx => by
          obtain rfl := (List.mem_replicate.mp hx).2
          exact hone idx
      have hu0 : (us.map out).sum = 0 := map_sum_eq_zero hidx
      have hp_le : ((flatPairs ps).map out).sum ≤ 62 := by
        have h1 := map_sum_le_length (flatPairs ps) hout_le
        rw [flatPairs_length] at h1
        omega
      have hx0 := hout_le x0
      omega
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
