import FormalProof4FHE.LWE.GSWOneCircularPhaseTensorExpansion

/-! # Uniform control after a label chooses the erasures -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTensor
open PhaseClipping
open scoped ComplexConjugate
open PhasePacking

section
variable {X G I : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Pick" => G → I
local notation "Weight" => (G → I) → ℂ
local notation "n" => Fintype.card G
local notation "N" => Fintype.card I

variable [Fintype X] [Nonempty X] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {x : X → G → I → Fin 4} (hx : Marginal x)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    {q a : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hd : 14 ≤ (D:ℝ)*q)
    (ha : 1 ≤ a)

include hx hD hm hq hu hd ha in
theorem weighted (h : ℕ) {v : Batch} (hv : Select x v)
    {f : X → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) {w : Weight} (hw : ∀ u, ‖w u‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, w u * row (v t) (f t) u‖ ≤
      mass w * rate n h a + totalCost n m h q + fee n N D m := by
  refine transfer hx hv hD hm ?_ ?_ (fun z hz ↦
    finite hv hz (fun j ↦ hf (z j).1) hq hu hd ha hm h hw)
  · intro t
    refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw u)).trans (unit_row hv t (hf t) u)
  have hh := rate_nonneg n h ha
  have he := mass_nonneg w
  unfold totalCost
  positivity

noncomputable def tags {L : Type} (tag : Pick → L) (l : L) (u : Pick) : ℂ :=
  if tag u = l then 1 else 0

omit [Fintype X] [Nonempty X] [DecidableEq I] in
theorem sum_mass {L : Type} [Fintype L] (tag : Pick → L) :
    (∑ l, mass (tags tag l)) = 1 := by
  unfold mass
  rw [← Finset.expect_sum_comm]
  have he (u : Pick) : (∑ l, ‖tags tag l u‖) = 1 := by
    simp [tags,apply_ite norm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

noncomputable def extra (ng size D m h : ℕ) (q : ℝ) :=
  totalCost ng m h q + fee ng size D m

noncomputable def bound (ng size labels D m h : ℕ) (q a : ℝ) :=
  rate ng h a + labels * extra ng size D m h q

include hx hD hm hq hu hd ha in
theorem labeled (h : ℕ) {L : Type} [Fintype L] (tag : Pick → L) {v : L → Batch}
    (hv : ∀ l, Select x (v l)) {f : L → X → ℂ} (hf : ∀ l t, ‖f l t‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, row (v (tag u) t) (f (tag u) t) u‖ ≤
      bound n N (Fintype.card L) D m h q a := by
  have he (t : X) (u : Pick) : row (v (tag u) t) (f (tag u) t) u =
      ∑ l, tags tag l u * row (v l t) (f l t) u := by
    simp [tags,ite_mul]
  simp only [he,Finset.expect_sum_comm]
  have hw (l : L) (u : Pick) : ‖tags tag l u‖ ≤ 1 := by unfold tags; split <;> simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ) fun l _ ↦
    weighted hx hD hm hq hu hd ha h (hv l) (hf l) (hw l)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,sum_mass,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
  unfold bound extra
  exact le_of_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTensor
