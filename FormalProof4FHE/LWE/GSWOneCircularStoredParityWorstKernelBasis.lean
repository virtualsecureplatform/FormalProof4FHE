import FormalProof4FHE.LWE.GSWOneCircularWeightedRow
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstGroupTest

/-! # Kernel directions over a power of two without a unit pivot hypothesis -/

open Matrix
open scoped Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure

variable {n q r : ℕ} [NeZero q] (hq : ∃ d, q = 2^d)
open GSWSelfKey

include hq in
theorem common_pivot [Nonempty (Fin n)] (a : Fin n → ZMod q) :
    ∃ p, ∀ i, ∃ c : ZMod q, a i = c * a p := by
  obtain ⟨d,hd⟩ := hq
  choose e _ he using fun i ↦ (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.gcd (a i).val q ∣ 2^d by rw [← hd]; exact Nat.gcd_dvd_right _ _)
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨p,fun i ↦ ?_⟩
  have h : Nat.gcd (a p).val q ∣ Nat.gcd (a i).val q := by
    rw [he,he]
    exact pow_dvd_pow 2 (hp i (Finset.mem_univ i))
  obtain ⟨x,hx⟩ := h.trans (Nat.gcd_dvd_left _ _)
  refine ⟨(a p)⁻¹ * x,?_⟩
  rw [mul_comm _ (a p),← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hx,
    ZMod.natCast_zmod_val]

include hq in
/-- At most one new coordinate is set aside per equation. Outside those
coordinates the constructed kernel directions agree with the standard basis. -/
theorem kernel_basis (W : Fin r → Fin n → ZMod q) :
    ∃ (S : Finset (Fin n)) (Z : Fin n → Fin n → ZMod q), S.card ≤ r ∧
      (∀ i j, W j ⬝ᵥ Z i = 0) ∧
      ∀ i l, l ∉ S → Z i l = if l = i then 1 else 0 := by
  induction r with
  | zero =>
    exact ⟨∅,fun i l ↦ if l = i then 1 else 0,by simp,
      fun _ j ↦ Fin.elim0 j,fun _ _ _ ↦ rfl⟩
  | succ r ih =>
    obtain ⟨S,Z,hs,hz,hu⟩ := ih (fun j ↦ W j.succ)
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨p,hp⟩ := common_pivot hq (fun i ↦ W 0 ⬝ᵥ Z i)
      choose c hc using hp
      refine ⟨insert p S,fun i ↦ Z i - c i • Z p,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),?_,?_⟩
      · intro i j
        rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
        cases j using Fin.cases with
        | zero => exact sub_eq_zero.mpr (hc i)
        | succ j => simp only [hz,mul_zero,sub_self]
      intro i l hl
      simp only [Finset.mem_insert,not_or] at hl
      simp [hu _ l hl.2,hl.1]
    exact ⟨S,Z,hs.trans (Nat.le_succ _),fun i ↦ (hn ⟨i⟩).elim,hu⟩


def deficient (W : Fin r → Fin n → ZMod q) (s : Fin n → Bool) :=
  ¬ ∃ z : Fin n → ZMod q, (∀ j, W j ⬝ᵥ z = 0) ∧ IsUnit (binaryEmbed s ⬝ᵥ z)

include hq in
theorem deficient_card (W : Fin r → Fin n → ZMod q) :
    (Finset.univ.filter (deficient W)).card ≤ 2^r := by
  obtain ⟨S,Z,hs,hz,hu⟩ := kernel_basis hq W
  have step (s t : Fin n → Bool) (h : ∀ l ∈ S, s l = t l)
      (ds : deficient W s) (dt : deficient W t)
      (i : Fin n) (a : s i = false) (b : t i = true) : False := by
    have hi : i ∉ S := fun h' ↦ by have := h i h'; simp [a,b] at this
    have he : binaryEmbed t ⬝ᵥ Z i = binaryEmbed s ⬝ᵥ Z i + 1 := by
      rw [← sub_eq_iff_eq_add',← sub_dotProduct,dotProduct,Finset.sum_eq_single i]
      · simp [binaryEmbed,a,b,hu i i hi]
      · intro l _ hl
        by_cases hh : l ∈ S
        · simp [binaryEmbed,h l hh]
        simp [hu i l hh,hl]
      simp
    rcases Triangle.FreeMask.Extract.Row.adjacent (binaryEmbed s ⬝ᵥ Z i) hq with h1|h1
    · exact ds ⟨Z i,hz i,h1⟩
    exact dt ⟨Z i,hz i,he.symm ▸ h1⟩
  let U := Finset.univ.filter (deficient W)
  let f : U → S → Bool := fun s i ↦ s.val i.val
  have hf : Function.Injective f := by
    intro s t h
    have he : ∀ l ∈ S, s.val l = t.val l := fun l hl ↦ congrFun h ⟨l,hl⟩
    have ds := (Finset.mem_filter.mp s.property).2
    have dt := (Finset.mem_filter.mp t.property).2
    apply Subtype.ext
    funext i
    cases a : s.val i <;> cases b : t.val i
    · rfl
    · exact (step _ _ he ds dt i a b).elim
    · exact (step _ _ (fun l hl ↦ (he l hl).symm) dt ds i b a).elim
    rfl
  have hc := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hs)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
