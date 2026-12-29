module
public import FormalProof4FHE.HasteBoots.HayateFiatShamir

@[expose] public section
/-!
# Separating two addresses chosen on a quantum output path

A random subset separates any ordered pair of distinct addresses
with probability one quarter. The subset is used only in the proof.
We take the average after the public oracle and the adversary's
output have been fixed. A dummy point handles a missing first read.
-/
namespace FormalProof4FHE.HasteBoots.HayatePartition

open HayateFiatShamir (avg avg_const avg_mono avg_le avg_permute success)
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Mask (X : Type) := Option X → Bool

variable {X : Type} [DecidableEq X]

def swap (a b : Option X) (u : Mask X × Bool × Bool) : Mask X × Bool × Bool :=
  (Function.update (Function.update u.1 a u.2.1) b u.2.2,u.1 a,u.1 b)

theorem twice (a b : Option X) (ne : a ≠ b) : Function.Involutive (swap a b) := by
  rintro ⟨f,i,j⟩
  apply Prod.ext
  · funext x
    by_cases ha : x = a
    · simp [swap,ha,ne]
    by_cases hb : x = b
    · simp [swap,hb]
    simp [swap,ha,hb]
  simp [swap,ne]

variable [Fintype X]

theorem quarter (a b : Option X) (ne : a ≠ b) (c : ℝ≥0∞) :
    c = 4 * avg (fun m : Mask X => if m a = true ∧ m b = false then c else 0) := by
  let e := (twice a b ne).toPerm
  have h := avg_permute e (fun p => if p.2.1 = true ∧ p.2.2 = false then c else 0)
  change avg (fun m : Mask X => avg (fun _ : Bool × Bool =>
    if m a = true ∧ m b = false then c else 0)) =
      avg (fun _ : Mask X => avg (fun p : Bool × Bool =>
        if p.1 = true ∧ p.2 = false then c else 0)) at h
  simp only [avg_const] at h
  rw [h]
  simp only [avg,Fintype.card_prod,Fintype.card_bool,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num
  rw [← mul_assoc,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

variable {Y : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)

theorem separate (win : (X → Y) → (Σ B, W B) → Prop)
    (hit : Mask X → (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f l, win f l → ∃ a b : Option X, a ≠ b ∧
      ∀ m : Mask X, m a = true → m b = false → hit m f l)
    {ε : ℝ≥0∞} (price : ∀ m, success I adv ρ (hit m) ≤ ε) :
    success I adv ρ win ≤ 4 * ε := by
  refine le_trans ?_ (mul_le_mul' (le_rfl : (4:ℝ≥0∞) ≤ 4) (avg_le price))
  unfold success avg
  conv_rhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro f _
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True),
    ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro l
  by_cases h : win f l
  · obtain ⟨a,b,ne,all⟩ := cover f l h
    refine (quarter a b ne _).le.trans ?_
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    by_cases yes : m a = true ∧ m b = false
    · simp [yes,all m yes.1 yes.2,h]
    simp [yes]
  simp [h]

end
end FormalProof4FHE.HasteBoots.HayatePartition
