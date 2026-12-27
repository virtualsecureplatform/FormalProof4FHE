import FormalProof4FHE.LWE.GSWOneCircularSketchNoisy

/-! # Generating an additive image by original columns modulo a power of two -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
open GSWSampling GSWSelfKey Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Sketch (Vec Bits Mask)

/-! ## Choosing a coordinate over the full power-of-two ring -/

section

variable {m d q : ℕ}

theorem divides {w : ℕ} {a b : ZMod (2^w)}
    (h : Nat.gcd a.val (2^w) ≤ Nat.gcd b.val (2^w)) : a ∣ b := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right a.val (2^w))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right b.val (2^w))
  have hd : Nat.gcd a.val (2^w) ∣ Nat.gcd b.val (2^w) := by
    rw [hi,hj] at h ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
  obtain ⟨u,hu⟩ := hd.trans (Nat.gcd_dvd_left b.val _)
  refine ⟨a⁻¹ * u,?_⟩
  rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hu,ZMod.natCast_zmod_val]

theorem split (hq : ∃ w : ℕ, q = 2^w) (a : Fin m → ZMod q) (hm : 0 < m) :
    ∃ (i : Fin m) (c : Fin m → ZMod q), ∀ j, a j = c j * a i := by
  obtain ⟨w,rfl⟩ := hq
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i ↦ Nat.gcd (a i).val (2^w)) Finset.univ_nonempty
  have h (j : Fin m) : a i ∣ a j := divides (hi j (Finset.mem_univ _))
  choose c hc using show ∀ j, ∃ x, a j = a i * x from h
  exact ⟨i,c,fun j ↦ (hc j).trans (mul_comm _ _)⟩

theorem coordinates [NeZero q] (L : Vec q m →+ Vec q d) (x : Vec q m) (b : Fin d) :
    L x b = ∑ i, x i * L (Pi.single i 1) b := by
  have he : (∑ i, (x i).val • (Pi.single i 1 : Vec q m)) = x := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp [nsmul_eq_mul,Pi.single_apply]
  conv_lhs => rw [← he,map_sum]
  simp only [Finset.sum_apply,map_nsmul,Pi.smul_apply]
  simp only [nsmul_eq_mul,ZMod.natCast_zmod_val]

end

/-! ## A set of at most d original columns generates the entire image -/

section

variable {m d q : ℕ}

theorem generators (hq : ∃ w : ℕ, q = 2^w) (v : Fin m → Vec q d) :
    ∃ S : Finset (Fin m), S.card ≤ d ∧ ∀ x : Vec q m, ∃ y : Vec q m,
      (∀ j ∉ S, y j = 0) ∧ ∀ b, (∑ j, y j * v j b) = ∑ j, x j * v j b := by
  induction d with
  | zero =>
    exact ⟨∅,by simp,fun x ↦ ⟨0,fun _ _ ↦ rfl,fun b ↦ Fin.elim0 b⟩⟩
  | succ d ih =>
    by_cases hm : 0 < m
    · obtain ⟨i,c,hc⟩ := split hq (fun j ↦ v j 0) hm
      let w := fun j (b : Fin d) ↦ v j b.succ - c j * v i b.succ
      obtain ⟨S,hS,hs⟩ := ih w
      refine ⟨insert i S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),?_⟩
      intro x
      obtain ⟨z,hz,he⟩ := hs x
      let t := (∑ j, x j * c j) - ∑ j, z j * c j
      let y := fun j ↦ z j + if j = i then t else 0
      refine ⟨y,?_,?_⟩
      · intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        simp [y,hj.1,hz _ hj.2]
      have hy (b : Fin (d+1)) :
          (∑ j, y j * v j b) = (∑ j, z j * v j b) + t * v i b := by
        simp [y,add_mul,Finset.sum_add_distrib,ite_mul]
      intro b
      rw [hy]
      cases b using Fin.cases with
      | zero =>
        have hf (a : Vec q m) : (∑ j, a j * v j 0) = (∑ j, a j * c j) * v i 0 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j,mul_assoc]
        rw [hf,hf]
        unfold t
        ring
      | succ b =>
        have h := he b
        simp only [w,mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul] at h
        unfold t
        rw [sub_mul]
        linear_combination h
    · have : m = 0 := by omega
      subst m
      exact ⟨∅,by simp,fun x ↦ ⟨x,fun j ↦ Fin.elim0 j,fun _ ↦ rfl⟩⟩

theorem support [NeZero q] (hq : ∃ w : ℕ, q = 2^w) (L : Vec q m →+ Vec q d) :
    ∃ S : Finset (Fin m), S.card ≤ d ∧ ∀ x, ∃ y, (∀ j ∉ S, y j = 0) ∧ L y = L x := by
  obtain ⟨S,hs,h⟩ := generators hq (fun i ↦ L (Pi.single i 1))
  refine ⟨S,hs,fun x ↦ ?_⟩
  obtain ⟨y,hy,he⟩ := h x
  exact ⟨y,hy,funext fun b ↦ by rw [coordinates,coordinates]; exact he b⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
