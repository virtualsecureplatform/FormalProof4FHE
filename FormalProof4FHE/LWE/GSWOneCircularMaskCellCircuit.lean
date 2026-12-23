import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCircuit
import FormalProof4FHE.LWE.GSWOneCircularMaskCellJoint

/-! # Ordinary binary LWE cost of the single-entry comparison -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Circuit
open GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWQuadraticPreimage Extrapolate
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit

variable {q n w : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p r : ℕ)
local notation "M" => errorCount g n p
local notation "Wide" => BatchTranscript (ZMod q) n (r+M)
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Coins" => Fin M → ZMod q
variable (D : Observer g n p) (χ extra : ProbComp (ZMod q))

def translated (z : Raw) (x : Raw) := liftObserver g n p D (x + z)

theorem shifted (z : Raw) (hq : q = 2^w) {b : ℕ} (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q n (r+M) w)
      (Joint.run (fun (_ : BatchTranscript (ZMod q) n r) ↦
        NoiseFlooding.reduction extra (translated g p D z))) ((n+1)*M*w*w+b) := by
  let prep := fun (v : Coins) (x : Wide) ↦ storeTranscript g
    ((splitEquiv (ZMod q) n r M x).2 + ((0,v) + z))
  have hp (v : Coins) : Builds (batch q n (r+M) w) (pull (prep v) (stored g p n w))
      ((n+1)*M*w*w) := by
    let e := Prefix.splitAt (le_refl n)
    have he : prep v = prepare g p e (Fin.natAdd r) ((0,v) + z) := by
      funext x
      apply congrArg (storeTranscript g)
      apply Prod.ext
      · funext i j
        have hi : e (.inl i) = i := rfl
        rw [← hi,copy,hi]
        rfl
      · rfl
    rw [he]
    exact prep_size g p e hq _ _
  have hc := IntervalCover.Circuit.randomized (ProbComp.sampleIID M extra) prep D hp hd
  convert hc using 1
  funext x
  simp only [Joint.run,Function.uncurry,NoiseFlooding.reduction,NoiseFlooding.flood,
    bind_assoc,pure_bind,liftObserver,translated,prep,← add_assoc]
  congr 1
  funext v
  generalize (splitEquiv (ZMod q) n r M x).2 = t
  cases t
  simp only [Prod.mk_add_mk,add_zero]

noncomputable def gap (z : Raw) :=
  LearningWithErrors.realAdvantage (binary n M χ)
    (NoiseFlooding.reduction extra (translated g p D z))

theorem bound :
    ∃ z : Raw, LearningWithErrors.realAdvantage (binary n M χ)
      (NoiseFlooding.reduction extra (challenge g p D)) ≤ gap g p D χ extra z := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (gap g p D χ extra) Finset.univ_nonempty
  refine ⟨z,?_⟩
  let L := binary n M χ
  let R := LearningWithErrors.distr L >>= NoiseFlooding.flood extra
  let U := LearningWithErrors.uniformDistr L >>= NoiseFlooding.flood extra
  have he (T : Raw → ProbComp Bool) : LearningWithErrors.realAdvantage L
      (NoiseFlooding.reduction extra T) = |delta R U T| := by
    rw [advantage_eq_boolDistAdvantage]
    simp only [delta,score,R,U,bind_assoc]
    rfl
  have hb (v : Raw) : |delta R U (translated g p D v)| ≤ gap g p D χ extra z := by
    rw [← he]
    exact hz v (Finset.mem_univ _)
  have h0 := hb 0
  unfold translated at h0
  simp only [add_zero] at h0
  have h1 : |delta R U (endpoint g p D)| ≤ gap g p D χ extra z := by
    rw [delta,endpoint,Square.mix_score,Square.mix_score,← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
    have hy := hb (pad g p y - (linear g p,0))
    unfold translated at hy
    unfold simulate
    simpa only [delta,sub_eq_add_neg,add_assoc] using hy
  rw [he,challenge,delta_signed,pow_zero,one_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_sub _ _).trans (by linarith))

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit (HardAt)
variable (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} {a : ℕ → ℕ}

theorem narrow_bound (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (d := dimension) (tester A) k)) := by
  have ht (k : ℕ) : ∃ f : IntervalCover.Circuit.Input a k → Bool,
      Builds (IntervalCover.Circuit.sources a k) {f} ((budget P).eval k) ∧
      Prefix.narrowCost (d := dimension) (tester A) k ≤ IntervalCover.Circuit.expense a k f := by
    obtain ⟨z,hz⟩ := bound (native k) (publicSamples k) (A k) (narrow k) (fresh k)
    have hc := shifted (native k) (publicSamples k) (a k) (A k) (fresh k) z
      (show modulus k = 2 ^ width k by unfold modulus width; rfl) (hd k)
    let L := binary (dimension k) (a k + count k) (narrow k)
    obtain ⟨f,hf,he⟩ := fix _ hc (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
    rw [budget_eval]
    refine ⟨f,hf.budget (by unfold count; omega),hz.trans ?_⟩
    unfold L at he
    rw [Joint.right] at he
    rw [gap,IntervalCover.Circuit.expense,advantage_eq_boolDistAdvantage,
      advantage_eq_boolDistAdvantage]
    exact he
  choose f hf he using ht
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (he k)) (hl (budget P) f hf)

theorem single_iff (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |MaskCell.single A k|) :=
  circular_iff_single A (narrow_bound A hd hl)

theorem ordinary_iff (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |ordinary A k|) :=
  circular_iff_ordinary A (narrow_bound A hd hl)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Circuit
