import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleDisagreement

/-! # Nested differences with one binary LWE challenge -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
open Interaction Extrapolate Sides GSWSampling Tangent.Clique

section General
variable {m : ℕ} {α : Type} (X Y : ProbComp α) (r : ℕ)
  (T : Groups m → Groups m → α → ProbComp Bool)

def full (i j : ℕ) : α → ProbComp Bool :=
  if hi : node 1 r i ≤ m then
    if hj : node 1 r j ≤ m then uniformTest (fun S ↦ uniformTest (T S) _ hj) _ hi
    else fun _ ↦ pure false
  else fun _ ↦ pure false

theorem mean_scale (c : ℝ) (j : ℕ) (f : Groups m → ℝ) :
    c * mean f j = mean (fun S ↦ c * f S) j := by
  simp only [mean, ← mul_div_assoc, Finset.mul_sum]

theorem full_delta (hr : r^2 ≤ m) (F : Groups m → Groups m → ℝ)
    (ht : ∀ U V, 2 * delta X Y (T U V) = F U V) :
    2 * (factor r : ℝ)^2 * delta X Y (runGrid r (full r T)) =
      Sides.residual 1 r F := by
  rw [runGrid,sq,mul_assoc,mul_assoc,line_delta,← line_mul,← line_mul]
  refine line_congr r fun i hi ↦ ?_
  rw [line_delta, ← line_mul]
  refine line_congr r fun j hj ↦ ?_
  rw [full,dite_eq_left (fits_node r hr i hi),dite_eq_left (fits_node r hr j hj),
    uniform_delta,mean_scale,layers]
  simp_rw [uniform_delta,mean_scale,ht]

def stack (d t : ℕ) (A : α → ProbComp Bool) (B : Groups m → α → ProbComp Bool)
    (i : ℕ) : α → ProbComp Bool :=
  if i = t then A
  else if hi : node d t i ≤ m then uniformTest B _ hi
  else fun _ ↦ pure false

theorem stack_delta (d t : ℕ) (hn : d*t^2 ≤ m) (A : α → ProbComp Bool)
    (B : Groups m → α → ProbComp Bool) (L c : ℝ) (F : Groups m → ℝ)
    (ha : L * delta X Y A = F ∅ + c)
    (hb : ∀ W, d ≤ W.card → L * delta X Y (B W) = F W) :
    L * factor t * delta X Y (runLine t (stack d t A B)) =
      line t (fun i ↦ mean F (node d t i)) + (-1:ℝ)^t * c := by
  have he (i : ℕ) (hi : i ≤ 2*t) :
      L * delta X Y (stack d t A B i) =
        mean F (node d t i) + (if i = t then c else 0) := by
    by_cases h : i = t
    · subst i
      simp [stack,ha,node_center,mean,layer]
    obtain ⟨hl,hu⟩ := node_range (d := d) hi h
    rw [stack,ite_eq_right h,dite_eq_left (hu.trans hn),ite_eq_right h,add_zero,
      uniform_delta,mean_scale]
    unfold mean
    congr 1
    exact Finset.sum_congr rfl fun W hw ↦ hb W (hl.trans_eq (Finset.mem_powersetCard.mp hw).2.symm)
  rw [mul_assoc,line_delta,← line_mul,line_congr t he]
  have hx := Sides.center t c
  rw [← hx]
  simp only [line,mul_add,Finset.sum_add_distrib,add_div]

end General

variable {m n d : ℕ} (fit : d * (m*m) ≤ n) {q : ℕ} [NeZero q]
    (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (D : Observer g n p) (r t : ℕ)
local notation "M" => errorCount g n p
local notation "X" => LearningWithErrors.distr (binary d M χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary d M χ)

def inner (W : Groups n) :=
  runGrid r (full r (fun S T : Groups m ↦ Extrapolate.signed 0
    (padded h g p D W (strip fit true S) (strip fit false T)) (base h g p D)))

def test := runLine t (stack d t (challenge fit h g p D r) (inner fit h g p D r))

noncomputable def outer (W : Groups n) := Sides.residual 1 r (face fit g p χ D W)

theorem identity (hr : r^2 ≤ m) (hp : 0 < r) (hn : d*t^2 ≤ n) :
    2 * (factor r : ℝ)^2 * factor t * delta X Y (test fit h g p D r t) =
      line t (fun i ↦ mean (outer fit g p χ D r) (node d t i)) +
        (-1:ℝ)^t * Direct.curve g p χ D ∅ := by
  refine stack_delta X Y d t hn _ _ _ _ _ ?_ ?_
  · have he : face fit g p χ D ∅ = surface fit g p χ D := by
      funext U V
      exact empty g p χ D _ _
    rw [outer,he]
    exact grid_eq r X Y (surface fit g p χ D) _ (compareAt fit h g p D) hr hp
      (fun V ↦ on_axis g p χ D _ _ (.inl (by simp [strip])))
      (fun U ↦ on_axis g p χ D _ _ (.inr (by simp [strip])))
      (fun U V hu hv ↦ by
        rw [compareAt,delta_signed,single_eq h g p χ D _ _ (common fit U V hu hv),surface]
        ring)
  intro W hw
  unfold inner outer
  refine full_delta X Y r _ hr _ fun U V ↦ ?_
  rw [delta_signed,padded_eq h g p χ D W _ _ hw,face]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
