import FormalProof4FHE.LWE.GSWOneCircularFourProbeComparison

/-! # Applying the phase bound to a secret flipped on a selection -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open RowColumn (change)
open PairBalance (test)
open PhaseClipping (part)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction
open ExposedGroups (positions selected clear)
open FreshSphere (flip)
open FourProbe (wave)

/-! ## The character of a secret flipped on a selection -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Rot" => Fin (dimension k) → Fin 4

variable {n : ℕ}
local notation "I" => Fin (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ix" => Fin (2*(k+1)^4)
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "A" e:arg u:arg => positions k (selected k e u)

noncomputable def sign (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then Equiv.swap 1 3 else Equiv.refl _

theorem sign_one (x : Fin 4) :
    PhaseClipping.phase x * PhaseClipping.phase (sign true x) = 1 := by
  have he : PhaseClipping.phase 3 = -Complex.I := by
    change Complex.I ^ 3 = _
    rw [pow_succ,Complex.I_sq,neg_one_mul]
  have h₀ : PhaseClipping.phase 0 = 1 := pow_zero _
  have h₁ : PhaseClipping.phase 1 = Complex.I := pow_one _
  have h₂ : PhaseClipping.phase 2 = -1 := Complex.I_sq
  have hh : Complex.I * Complex.I = -1 := by rw [← sq,Complex.I_sq]
  have hz : sign true 0 = 0 := by decide
  have ht : sign true 2 = 2 := by decide
  have ho : sign true 1 = 3 := by decide
  have hr : sign true 3 = 1 := by decide
  fin_cases x <;> norm_num [hz,ht,ho,hr,h₀,h₁,h₂,he,hh]

theorem flip_product (t : Ks) (S : Rows) (x : Rot) :
    wave k (flip t S) x =
      wave k t x * ∏ i ∈ S, PhaseClipping.phase (sign (t i) (x i)) := by
  have he : S = Finset.univ ∩ S := (Finset.univ_inter _).symm
  rw [FourProbe.product,FourProbe.product]
  conv_rhs => rhs; rw [he,← Finset.prod_ite_mem]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ S <;> cases ht : t i <;> simp [FreshSphere.flip,h,ht,sign_one]
  rfl

noncomputable def choice (e : Grid) (t : Ks) (x : Rot) (j : Fin n) (i : Ix) :=
  sign (t (e (j,i))) (x (e (j,i)))

theorem unpack (e : Grid) (t : Ks) (u : All) (x : Rot) :
    wave k (flip t (A e u)) x =
      wave k t x * ∏ j, PhaseClipping.phase (choice k e t x j (u j)) := by
  rw [flip_product,positions,Finset.prod_map]
  rfl

theorem marginal (e : Grid) (t : Ks) : PhasePacking.Marginal (choice k e t) := by
  intro j f
  let h : Ix ↪ I := ⟨fun i ↦ e (j,i),fun _ _ hh ↦ congrArg Prod.snd (e.injective hh)⟩
  let l : Equiv.Perm (Ix → Fin 4) := Equiv.piCongrRight fun i ↦ sign (t (h i))
  refine (WordPacking.projected h (fun y ↦ f (l y))).trans ?_
  exact Fintype.expect_equiv l _ _ fun _ ↦ rfl

end

/-! ## Keeping a mask test only on clean selections -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Rot" => Fin (dimension k) → Fin 4

variable {n : ℕ}
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ix" => Fin (2*(k+1)^4)
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "A" e:arg u:arg => positions k (selected k e u)

noncomputable def entries (e : Grid) (t : Ks) (B : Rows) (x : Rot) (j : Fin n) (i : Ix) :=
  if e (j,i) ∉ B then PhaseClipping.phase (choice k e t x j i) else 0

theorem exact_row (e : Grid) (t : Ks) (B : Rows) (x : Rot) (u : All) (f : ℝ) :
    PhasePacking.row (entries k e t B x) (wave k t x * f) u =
      wave k (FreshSphere.flip t (A e u)) x * (↑(f * clear k (A e u) B) : ℂ) := by
  have h : Disjoint (A e u) B ↔ ∀ j ∈ (Finset.univ : Finset (Fin n)), e (j,u j) ∉ B := by
    simp [positions,ExposedGroups.selected,Finset.disjoint_left]
    rfl
  rw [unpack,PhasePacking.row,clear]
  simp only [entries, Finset.prod_ite_zero, h]
  split <;> push_cast <;> ring

theorem complex_bound {a : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (e : Grid) (t : Ks) {J : Type} [Fintype J] (hl : Fintype.card J ≤ (2*n+1)^(FreeSet.aux k))
    (tag : (All) → J) (B : J → (Rot) → Rows) (f : J → (Rot) → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) :
    ‖𝔼 x, 𝔼 u, wave k (FreshSphere.flip t (A e u)) x *
      (↑(f (tag u) x * clear k (A e u) (B (tag u) x)) : ℂ)‖ ≤ PhaseBudget.bill k n a := by
  let v := fun (j : J) (x : Rot) ↦ entries k e t (B j x) x
  let b : J → (Rot) → ℂ := fun j x ↦ wave k t x * (f j x:ℂ)
  have hv (j : J) : PhasePacking.Select (choice k e t) (v j) := by
    intro x g₀ i
    dsimp only [v,entries]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hb (j : J) (x : Rot) : ‖b j x‖ ≤ 1 := by
    rw [show b j x = wave k t x * (f j x:ℂ) by rfl,norm_mul,FourProbe.norm_wave,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact hf j x
  have h := PhaseBudget.apply k hk hn hl tag (marginal k e t) (v := v) hv (f := b) hb
  simpa only [v,b,exact_row] using h

theorem real_bound {a : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (e : Grid) (t : Ks) {J : Type} [Fintype J] (hl : Fintype.card J ≤ (2*n+1)^(FreeSet.aux k))
    (tag : (All) → J) (B : J → (Rot) → Rows) (f : J → (Rot) → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1) (l : Bool) :
    |𝔼 u, FourProbe.read k (FreshSphere.flip t (A e u)) l
      (fun x ↦ f (tag u) x * clear k (A e u) (B (tag u) x))| ≤ PhaseBudget.bill k n a := by
  have h := complex_bound k hk hn e t hl tag B f hf
  unfold FourProbe.read
  rw [Finset.expect_comm]
  cases l
  · simpa only [part,Bool.false_eq_true,ite_false,Complex.im_expect,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] using
      (Complex.abs_im_le_norm _).trans h
  simpa only [part,ite_true,Complex.re_expect,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero] using
    (Complex.abs_re_le_norm _).trans h

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseGroups
