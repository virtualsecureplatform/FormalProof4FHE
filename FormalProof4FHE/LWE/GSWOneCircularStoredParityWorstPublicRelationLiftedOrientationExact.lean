import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLimit

/-! # Exact alternating response at the identity for an abstract equality table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
open Tangent.Clique.Direct.Reorder (template orbit_bound)
namespace Limit
variable {n m : ℕ}
local notation "V" => Bits n
local notation "G" => Equiv.Perm (Fin n)

open scoped Classical
variable (p : Pairs n m) (f : Bits n → Bits n → ℝ)

def Aligned := (∀ s t, f s t ≠ 0 → ∀ x, p.Free x → s x = t x) ∧
  ∀ s, f s s = if p.Active s then (-1:ℝ)^m * test s s else 0

theorem initial (n : ℕ) : Aligned (Pairs.empty n) test := by
  constructor
  · intro s t h x _
    by_cases he : s = t
    · rw [he]
    simp [test,he] at h
  intro s
  have ha : (Pairs.empty n).Active s := fun l ↦ Fin.elim0 l
  simp [ha]

theorem next (h : Aligned p f) (i j : Fin n) (hi : p.Free i) (hj : p.Free j) (he : i ≠ j) :
    Aligned (p.push i j hi hj he) (vary f i j) := by
  let q := p.push i j hi hj he
  constructor
  · intro s t hn x hx
    have xi : x ≠ i := hx 0 false
    have xj : x ≠ j := hx 0 true
    have hx' : p.Free x := fun l b ↦ hx l.succ b
    by_cases hz : f s t = 0
    · have hw : f (s ∘ Equiv.swap i j) t ≠ 0 := fun e ↦ hn (sub_eq_zero.mpr (e.trans hz.symm))
      simpa [Equiv.swap_apply_of_ne_of_ne xi xj] using h.1 _ _ hw x hx'
    exact h.1 s t hz x hx'
  intro s
  have ha : q.Active s ↔ s j ≠ s i ∧ p.Active s := by
    constructor
    · exact fun a ↦ ⟨a 0,fun l ↦ a l.succ⟩
    rintro ⟨a,b⟩ l
    cases l using Fin.cases with
    | zero => exact a
    | succ l => exact b l
  change f (s ∘ Equiv.swap i j) s - f s s = if q.Active s then _ else _
  by_cases e : s j = s i
  · rw [show s ∘ Equiv.swap i j = s from funext (Equiv.apply_swap_eq_self e.symm)]
    simp [ha,e]
  have hz : f (s ∘ Equiv.swap i j) s = 0 := by
    by_contra hn
    exact e (by simpa using h.1 _ _ hn i hi)
  rw [hz,h.2]
  by_cases a : p.Active s <;> simp [ha,e,a,pow_succ]

theorem response (h : Aligned p f) (hm : 0 < m) :
    signedMean f 1 = (-1:ℝ)^m * (1/2)^m := by
  have line (a c : Bits m) (x : Bits (n-m-m)) :
      f (p.assemble (a,c,x)) (p.assemble (a,c,x)) =
        if c = fun i ↦ !(a i) then (-1:ℝ)^m else 0 := by
    rw [h.2]
    have he : p.Active (p.assemble (a,c,x)) ↔ c = fun i ↦ !(a i) := by
      simp only [Pairs.Active,(p.coords a c x _).1,(p.coords a c x _).2]
      constructor
      · intro hc
        funext i
        specialize hc i
        cases h₁ : c i <;> cases h₂ : a i <;> simp [h₁,h₂] at hc ⊢
      rintro rfl i
      simp
    by_cases ha : p.Active (p.assemble (a,c,x))
    · have hz : p.assemble (a,c,x) ≠ fun _ ↦ false := by
        intro h0
        have hh := ha ⟨0,hm⟩
        rw [h0] at hh
        exact hh rfl
      rw [ite_eq_left ha,ite_eq_left (he.mp ha)]
      simp [test,hz]
    rw [ite_eq_right ha,ite_eq_right (mt he.mpr ha)]
  change (𝔼 s, f s s) = _
  rw [p.split_mean]
  have inner (a : Bits m) (x : Bits (n-m-m)) :
      (𝔼 c, f (p.assemble (a,c,x)) (p.assemble (a,c,x))) = (-1:ℝ)^m * (1/2)^m := by
    simp_rw [line]
    rw [Fintype.expect_eq_sum_div_card]
    simp [Bits,div_eq_mul_inv]
  simp_rw [inner,Finset.expect_const Finset.univ_nonempty]

theorem sharp_aux (r : ℕ) (u : List (Fin n)) (b : ℝ) (h : Aligned p f)
    (hu : ∀ x, p.Free x → x ∉ u) (hr : 0 < m+r) (hn : 2*(m+r) ≤ n)
    (hb : Mixed r u (signedMean f) b) : (1/2:ℝ)^(m+r) ≤ b := by
  induction r generalizing m f u with
  | zero =>
    have ha := hb 1
    rw [response p f h hr,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg
      (by positivity)] at ha
    exact ha
  | succ r ih =>
    let a : Fin (n-m-m) := ⟨0,by omega⟩
    let c : Fin (n-m-m) := ⟨1,by omega⟩
    let i := p.pos (inr (inr a))
    let j := p.pos (inr (inr c))
    have hi : p.Free i := p.free_tail a
    have hj : p.Free j := p.free_tail c
    have he : i ≠ j := by
      intro e
      have he' : a = c := Sum.inr.inj (Sum.inr.inj (p.pos.injective e))
      exact absurd (congrArg Fin.val he') (by decide : (0:ℕ) ≠ 1)
    have hd := hb i j (hu i hi) (hu j hj) he
    rw [move] at hd
    rw [show m+r.succ = m+1+r by omega]
    refine ih _ _ _ (next p f h i j hi hj he) ?_ (by omega) (by omega) hd
    intro x hx
    have h₁ : x ≠ i := hx 0 false
    have h₂ : x ≠ j := hx 0 true
    have h₃ := hu x (fun l t ↦ hx l.succ t)
    simp [h₁,h₂,h₃]

theorem sharp (n m : ℕ) (hm : 0 < m) (hn : 2*m ≤ n) (b : ℝ) :
    Mixed m [] (signedMean (test (n := n))) b ↔ (1/2:ℝ)^m ≤ b := by
  constructor
  · intro h
    simpa using sharp_aux (Pairs.empty n) test m [] b (initial n) (by simp)
      (by omega) (by omega) h
  exact mixed_mono _ _ _ (all_mixed n m)

end Limit

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
