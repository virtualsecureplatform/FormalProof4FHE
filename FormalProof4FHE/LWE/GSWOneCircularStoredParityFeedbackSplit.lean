import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackOutputBound

/-! # Combining an affine summary of one response with a small nonlinear remainder -/

open scoped Classical BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Split
open Prediction (Bits)
open ParitySpace (plus tag)
open Output (deviation Few)
open Degree (Low)

variable {n : ℕ} (h u : Map n) (D : Finset (Bits n))

def join (x : Bits n) := plus (h x) (u x)

noncomputable def model (a z : Bits n) :=
  join (ParitySpace.model h D a) (Interpolation.model u z)

theorem flat_join {h u : Map n} (hh : Flat h) (hu : Flat u) : Flat (join h u) := by
  intro x y z
  funext i
  simp [join,hh x y z,hu x y z,plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]

theorem match_at (s x : Bits n) (ht : tag h D x = tag h D s)
    (he : deviation u x = deviation u s) :
    model h u D (tag h D s) s x = join h u x := by
  have hu : Interpolation.model u s x = u x := by
    have hx := Output.agreement u s x
    rw [he,decide_eq_true rfl] at hx
    exact of_decide_eq_true hx
  unfold model join ParitySpace.model
  rw [ht,ParitySpace.assoc,ParitySpace.twice,ParitySpace.zero,hu]

noncomputable def mean (a s : Bits n) :=
  𝔼 z, Sampler.credit (join h u) (solve (model h u D a z)) s

theorem positive (a s : Bits n) : 0 ≤ mean h u D a s :=
  Finset.expect_nonneg fun _ _ ↦ Sampler.positive _ _ _

def same (s x : Bits n) := decide (deviation u x = deviation u s)

theorem tag_low {r : ℕ} (ht : (Finset.univ.image (tag h D)).card ≤ 2^r) (s : Bits n) :
    Low r (fun x ↦ decide (tag h D x = tag h D s)) := by
  have hl := Degree.Isolation.fiber (Output.flat_low (ParitySpace.tag_flat h D) 0) s r ht
  simpa only [zero_add,one_mul] using hl

theorem projected (s : Bits n) (hs : join h u s = s)
    (hf : Flat (ParitySpace.model h D (tag h D s)))
    {r m : ℕ} (ht : (Finset.univ.image (tag h D)).card ≤ 2^r)
    (hu : Low m (same u s)) :
    1 ≤ (2:ℝ)^(r+m) * Sampler.credit (join h u) (solve (model h u D (tag h D s) s)) s := by
  let M := model h u D (tag h D s) s
  have hm : M s = s := (match_at h u D s s rfl rfl).trans hs
  have ha : Flat M := flat_join hf (Interpolation.flat u s)
  have hb : Sampler.Balanced (solve M) s :=
    fun x ↦ (equal ha hm (fixed ha hm x)).symm
  have hg : Good M (solve M) s := (invariant ha hm (indices n)).1
  let test := fun x ↦ decide (tag h D x = tag h D s) && same u s x
  have hl : Low (r+m) (fun x ↦ test (solve M x)) :=
    Degree.affine (Degree.product (tag_low h D ht s) hu) hg.flat
  have he := Degree.support _ _ hl s (by simp [hg.keeps,test,same])
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Sampler.credit,ite_eq_left hb]
  apply Finset.expect_le_expect
  intro x _
  unfold Degree.bit
  split
  next hx =>
    simp only [test,same,Bool.and_eq_true,decide_eq_true_eq] at hx
    have hw := (match_at h u D s _ hx.1 hx.2).symm.trans (fixed ha hm x)
    exact le_of_eq (ite_eq_left hw).symm
  split <;> norm_num

theorem lower (s : Bits n) (hs : join h u s = s)
    (hf : Flat (ParitySpace.model h D (tag h D s)))
    {r m : ℕ} (ht : (Finset.univ.image (tag h D)).card ≤ 2^r)
    (hu : Low m (same u s)) :
    1 ≤ (2:ℝ)^(r+m+m) * mean h u D (tag h D s) s := by
  let W := Sampler.credit (join h u) (solve (model h u D (tag h D s) s)) s
  have hle : Degree.mass (same u s) * W ≤ mean h u D (tag h D s) s := by
    unfold Degree.mass
    rw [Finset.expect_mul]
    apply Finset.expect_le_expect
    intro z _
    by_cases hz : deviation u z = deviation u s
    · have he : Interpolation.model u z = Interpolation.model u s := by
        apply Interpolation.anchor
        apply of_decide_eq_true
        exact (Output.agreement u s z).trans (decide_eq_true hz)
      simp only [Degree.bit,same,decide_eq_true_eq,hz,ite_true,one_mul,W,model,he,le_refl]
    simp only [Degree.bit,same,decide_eq_true_eq,ite_eq_right hz,zero_mul]
    exact Sampler.positive _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity))
  have hi := Degree.support m _ hu s (by simp [same])
  have hj : 1 ≤ (2:ℝ)^(r+m) * W := projected h u D s hs hf ht hu
  rw [pow_add _ (r+m),mul_comm _ ((2:ℝ)^m),mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hi hj

/-- Only a low-degree test for the particular deviation at s is needed. -/
def Simple (b : ℕ) (s : Bits n) := ∃ m : ℕ, 2^m ≤ b ∧ Low m (same u s)

theorem simple_of_few {b : ℕ} (hu : Few u b) (s : Bits n) : Simple u b s := by
  obtain ⟨d,r,hb,hc,hl⟩ := hu
  exact ⟨d*r,hb,Degree.Isolation.fiber hl s r hc⟩

noncomputable def total (s : Bits n) := ∑ a ∈ D, mean h u D a s

theorem nonneg (s : Bits n) : 0 ≤ total h u D s :=
  Finset.sum_nonneg fun _ _ ↦ positive _ _ _ _ _

open ParitySpace (trial progress)

theorem expected (s : Bits n) (hs : join h u s = s) (d : ℕ)
    (hc : ParitySpace.SmallImage h (2^d)) (hu : Simple u (2^d) s) :
    1 ≤ ((2:ℝ)^d)^4 * trial d (fun E ↦ total h u E s) := by
  obtain ⟨P,hp,hc,hf⟩ := hc
  obtain ⟨m,hm,hl⟩ := hu
  apply (ParitySpace.chance hp d).trans
  rw [show ((2:ℝ)^d)^4 = 2^d * ((2:ℝ)^d)^3 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← ParitySpace.scalar]
  apply ParitySpace.mono
  intro E he hcard
  unfold progress
  split
  next hh =>
    have hx := hh.elim id (ParitySpace.hit_of_progress P d hc E)
    have hr : (Finset.univ.image (tag h E)).card ≤ 2^d := by
      refine le_trans (Finset.card_le_card ?_) hcard
      intro z hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      exact ParitySpace.member hp hf hx he x
    have hb := lower h u E s hs (ParitySpace.model_flat hp hf hx _) hr hl
    have hw : (2:ℝ)^m ≤ 2^d := by exact_mod_cast hm
    apply hb.trans
    refine mul_le_mul ?_ ?_ (positive _ _ _ _ _) (by positivity)
    · rw [pow_add,pow_add,show ((2:ℝ)^d)^3 = 2^d * 2^d * 2^d by ring]
      gcongr
    exact Finset.single_le_sum (f := fun a ↦ mean h u E a s) (fun _ _ ↦ positive _ _ _ _ _)
      (ParitySpace.member hp hf hx he s)
  exact mul_nonneg (by positivity) (nonneg _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Split
