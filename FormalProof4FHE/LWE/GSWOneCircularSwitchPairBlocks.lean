import FormalProof4FHE.LWE.GSWOneCircularSwitchPairs

/-! # Matching two independent coordinate restrictions of the filtered pair sum -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs.Blocks
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball Ball.Many

variable {n d t : ℕ} (A : Bits n → ℝ)
local notation "LayoutD" => Fin d ⊕ Fin (n-d) ≃ Fin n

def label (e : LayoutD) (z : Bits n) := ((join e Bool).symm z).1

noncomputable def signed (x z : Bits n) := (Parity.walsh z x : ℝ) * A z

noncomputable def blockSum (e : LayoutD) (x : Bits n) (a : Bits d) :=
  ∑ b : Bits (n-d), signed A x (join e Bool (a,b))

theorem restriction (e : LayoutD) (x : Bits n) (u : Bits d) :
    synth (blockSum A e x) u = moved (synth A) x (join e Bool (u,Parity.emptyBits)) := by
  unfold moved synth blockSum
  conv_rhs => rw [← (join e Bool).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hz : Parity.walsh b Parity.emptyBits = 1 := by
    simp [Parity.walsh,Parity.bitSign,Parity.emptyBits]
  rw [Hadamard.product,Parity.walsh_join,hz,mul_one,Int.cast_mul,signed]
  ring

theorem block_energy {b : ℝ} (hs : smallOn d b (fun x ↦ (synth A x)^2 / 4))
    (e : LayoutD) (x : Bits n) : ∑ a, (blockSum A e x a)^2 ≤ 4 * b := by
  rw [diagonal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Flux.shift hs x e Parity.emptyBits) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun u _ ↦ ?_
  rw [restriction]
  simp only [moved,abs_of_nonneg (by positivity : 0 ≤ (synth A
    (Parity.combine x (join e Bool (u,Parity.emptyBits))))^2 / 4)]
  linarith

noncomputable def form (K : Bits d → Bits d → ℝ) (X Y : Bits d → ℝ) :=
  ∑ a, ∑ b, K a b * X a * Y b

def bounded (K : Bits d → Bits d → ℝ) (B : ℝ) :=
  ∀ X Y, 2 * |form K X Y| ≤ B * ((∑ a, (X a)^2) + ∑ b, (Y b)^2)

noncomputable def matching (π : Equiv.Perm (Bits d)) (w : Bits d → ℝ) (a b : Bits d) :=
  if π a = b then w a else 0

theorem match_bound (π : Equiv.Perm (Bits d)) (w : Bits d → ℝ) (hw : ∀ a, |w a| ≤ 1) :
    bounded (matching π w) 1 := by
  intro X Y
  simp only [form,matching,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,one_mul]
  rw [← Equiv.sum_comp π (fun b ↦ (Y b)^2),← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_assoc (w a),abs_mul]
  have hh := mul_le_of_le_one_left (abs_nonneg (X a * Y (π a))) (hw a)
  rw [abs_mul] at hh ⊢
  nlinarith [sq_nonneg (|X a| - |Y (π a)|),sq_abs (X a),sq_abs (Y (π a))]

noncomputable def weighted (K : Bits n → Bits n → ℝ) (v : Bits n) :=
  ∑ z, K z (Parity.combine z v) * A z * A (Parity.combine z v)

theorem expand (K : Bits n → Bits n → ℝ) (x : Bits n) :
    synth (weighted A K) x = form K (signed A x) (signed A x) := by
  unfold synth weighted form
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Fintype.sum_equiv (Parity.flipBy z) _ _ fun v ↦ ?_
  have he : Parity.walsh v x = Parity.walsh z x * Parity.walsh (Parity.combine z v) x := by
    have hw (y : Bits n) : Parity.walsh y x = Parity.walsh x y := by
      simp [Parity.walsh,Bool.and_comm]
    simp only [hw,Hadamard.product]
    rcases Parity.unit x z with h|h <;> simp [h]
  rw [he,Int.cast_mul]
  simp only [signed,Parity.flipBy,Equiv.coe_fn_mk]
  ring

def lift (e f : LayoutD) (K : Bits d → Bits d → ℝ) (z w : Bits n) :=
  K (label e z) (label f w)

theorem factor (e f : LayoutD) (K : Bits d → Bits d → ℝ) (x : Bits n) :
    synth (weighted A (lift e f K)) x = form K (blockSum A e x) (blockSum A f x) := by
  rw [expand,form,← (join e Bool).sum_comp,Fintype.sum_prod_type,form]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [← (join f Bool).sum_comp (fun b ↦ _ * _ * signed A x b),Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [lift,label,Equiv.symm_apply_apply,blockSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

noncomputable def window (t : ℕ) (K : Bits n → Bits n → ℝ) :=
  ∑ v ∈ Finset.univ.filter (fun v : Bits n ↦
    reach t < countOnes v ∧ reach t < n - countOnes v),
    weighted A K v * weightAt t (countOnes v) * weightAt t (n - countOnes v)

theorem stable_window (ht : 2 ≤ t) (K : Bits n → Bits n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ x, |synth (weighted A K) x| ≤ a) :
    |window A t K| ≤ (1 + (t:ℝ)^8)^2 * a := by
  let F := synth (weighted A K)
  have he : coefficient F = weighted A K := funext (extract _)
  have hh (x : Bits n) (S : Groups n) : |Ball.Many.total (coefficient F) x S| ≤ a := by
    have h : Ball.Many.total (coefficient F) x S = Ball.probe F x S := (Ball.expansion F x S).symm
    rw [h]
    exact (Ball.probe_bound F x S).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hs _)
  have hu := Ball.Many.stable ht (mul_nonneg (by positivity) ha) _
    (Ball.Many.stable ht ha _ hh Parity.emptyBits) (Ball.Many.ones n) Parity.emptyBits ∅
  have hw : window A t K = middle t F := by rw [middle,he]; rfl
  rw [hw,middle_eq,sq,mul_assoc]
  simpa only [Ball.Many.total,Ball.Many.agrees_eq,Finset.notMem_empty,IsEmpty.forall_iff,
    implies_true,ite_true,mul_one,Ball.Many.residual,Ball.Many.remaining] using hu

theorem window_bound (ht : 2 ≤ t) {b B : ℝ} (hb : 0 ≤ b)
    (hs : smallOn d b (fun x ↦ (synth A x)^2 / 4)) (e f : LayoutD)
    (K : Bits d → Bits d → ℝ) (hB : 0 ≤ B) (hk : bounded K B) :
    |window A t (lift e f K)| ≤ (1 + (t:ℝ)^8)^2 * (B * (4*b)) := by
  refine stable_window A ht _ (by positivity) fun x ↦ ?_
  rw [factor]
  have he := (hk (blockSum A e x) (blockSum A f x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (block_energy A hs e x) (block_energy A hs f x)) hB)
  linarith

theorem remove (K : Bits n → Bits n → ℝ) :
    band t A - window A t (fun z w ↦ 1 - K z w) = window A t K := by
  simp only [band,window,weighted,corr,sub_mul,one_mul,Finset.sum_sub_distrib,sub_sub_cancel]


end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs.Blocks
