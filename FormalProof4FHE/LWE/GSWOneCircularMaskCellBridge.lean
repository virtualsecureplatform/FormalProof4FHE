import FormalProof4FHE.LWE.GSWOneCircularMaskCellCompose

/-! # From the composed response to the stored-key advantage -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic
open TFHE.Encryption.Security

section Finite

variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (s : Bits d)
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "N" => d.choose 2
local notation "Tri" => Raw (d.choose 2)

def firstCols {l : ℕ} (h : l ≤ m) (X : Raw m) : Raw l :=
  (fun i j ↦ X.1 i (Fin.castLE h j),fun j ↦ X.2 (Fin.castLE h j))

theorem prefix_law {l : ℕ} (h : l ≤ m) (K : Raw l → ProbComp Bool) :
    evalDist (Twin.fixed χ m s >>= fun X ↦ K (firstCols h X)) =
      evalDist (Twin.fixed χ l s >>= K) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d l r (pure s) binaryEmbed χ)
    (fun x ↦ K (TwoBlock.toTranscriptPair x).1)
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    embeddedBatchProblem, bind_assoc, pure_bind] at hs
  simp only [Twin.fixed,bind_assoc,pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [TwoBlock.toTranscriptPair,Prod.fst_add]
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]

theorem single (K : Recycle.Vec q d → ZMod q → ProbComp Bool) :
    evalDist (Twin.fixed χ 1 s >>= fun X ↦ K (fun i ↦ X.1 i 0) (X.2 0)) =
      evalDist (do
        let u ← $ᵗ Recycle.Vec q d
        let t ← χ
        K u (dotProduct (binaryEmbed s) u + t)) := by
  let E : Masks q d 1 ≃ Recycle.Vec q d :=
    ⟨fun A i ↦ A i 0,fun u i _ ↦ u i,fun A ↦ by ext i j; fin_cases j; rfl,fun _ ↦ rfl⟩
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  simp only [Twin.fixed,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have ht := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (headOutput_sampleIID_one_evalDist χ) (fun t ↦ K (E A) (dotProduct (binaryEmbed s) (E A) + t))
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at ht
  exact ht

variable (a : ℕ)

theorem table (h : N ≤ m) (K : Tri → ProbComp Bool) :
    evalDist (Twin.fixed χ m s >>= fun X ↦ K (Arithmetic.select (Fin.castLE h)
      (0,Triangle.signal a s) X)) = evalDist (triangle a χ d s >>= K) := by
  let H := fun X : Tri ↦ K (X.1,X.2 + Triangle.signal a s)
  have he (X : Raw m) : K (Arithmetic.select (Fin.castLE h) (0,Triangle.signal a s) X) =
      H (firstCols h X) := by simp [H,Arithmetic.select,firstCols]; rfl
  simp_rw [he]
  rw [prefix_law χ s h H]
  simp only [Twin.fixed,triangle,bind_assoc,pure_bind]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross Recycle.rows.symm Recycle.rows.symm.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [H,Recycle.encode,Recycle.batch,Equiv.apply_symm_apply,add_assoc]

def sourcePairs (d m : ℕ) := do
  let x ← Pair.instanceDraw d m χ
  let u ← Twin.fixed χ 1 x.1
  pure (x,u)

def project (h : N ≤ m) (w : (Bits d × Raw m) × Raw 1) :=
  ((fun i ↦ w.2.1 i 0),w.2.2 0,Arithmetic.select (Fin.castLE h)
    (0,Triangle.signal a w.1.1) w.1.2)

theorem joint_law (h : N ≤ m) (K : Recycle.Vec q d × ZMod q × Tri → ProbComp Bool) :
    evalDist (sourcePairs χ d m >>= fun w ↦ K (project a h w)) =
      evalDist (joint a χ false >>= K) := by
  simp only [sourcePairs,Pair.instanceDraw,joint,Bool.false_eq_true,ite_false,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  trans evalDist (Twin.fixed χ m x >>= fun X ↦ Twin.fixed χ 1 x >>= fun u ↦
    K (project a h ((x,X),u)))
  · simp only [Twin.fixed,bind_assoc,pure_bind]
  rw [evalDist_bind_bind_swap]
  refine (single χ x (fun u v ↦ Twin.fixed χ m x >>= fun X ↦
    K (u,v,Arithmetic.select (Fin.castLE h) (0,Triangle.signal a x) X))).trans ?_
  refine evalDist_bind_congr' _ fun u ↦ ?_
  refine evalDist_bind_congr' _ fun t ↦ ?_
  exact table χ x a h (fun Y ↦ K (u,dotProduct (binaryEmbed x) u + t,Y))


open GSWStoredSecurityView GSWMixedStoredView
open Interaction (Groups)

variable {n : ℕ} (g : GSWGadget.Parameters q) (p : ℕ) (E : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (D : Observer g n p) (h : d.choose 2 ≤ m)
local notation "M" => errorCount g n p
local notation "Out" => BatchTranscript (ZMod q) n M
local notation "W" => ((Bits d × Raw m) × Raw 1)
variable (t : Recycle.Coins (d.choose 2) (errorCount g n p)) (i : Fin (errorCount g n p))

def trial (z : Out) (w : W) :=
  Shared.read a g p E D (Fin.castLE h) (0,Triangle.signal a w.1.1) t i z w.1.2 w.2

theorem trial_score (z : Out) :
    score (sourcePairs χ d m) (trial a g p E D h t i z) =
      expectation (Pair.instanceDraw d m χ) (fun x ↦ acceptance χ
        (Shared.read a g p E D (Fin.castLE h) (0,Triangle.signal a x.1) t i z) x) := by
  unfold score sourcePairs
  simp only [bind_assoc,pure_bind]
  rw [probOutput_bind_eq_sum_fintype]
  simp only [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top),
    ENNReal.toReal_mul]
  rfl

theorem trial_bound (z : Out) (y : ZMod q) (β : ℝ)
    (hb : expectation (Pair.instanceDraw d m χ) (fun x ↦
      |response χ a g p E D (Fin.castLE h) (0,Triangle.signal a x.1) t i z y x|) ≤ β) :
    |score (sourcePairs χ d m) (trial a g p E D h t i z) -
      score (sourcePairs χ d m) (trial a g p E D h t i (z + (0,unitAt i y)))| ≤ β := by
  rw [trial_score,trial_score,← SquaredBias.expectation_sub]
  apply le_trans _ hb
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun x _ ↦ by
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_rfl

variable (R rounds : ℕ) (b : Bits (n-d)) (B : Masks q (n-d) (errorCount g n p))
  (U : Groups (errorCount g n p)) (y : Recycle.Vec q (errorCount g n p)) (v : ZMod q)
local notation "X" => (joint a χ (d := d) false >>= TableGame.compile R rounds E a g p i)

theorem staged_score :
    score X (fun Y ↦ Block.read g p (MaskCell.test g p D U y) E b B (perturb g p i v Y)) =
    score (sourcePairs χ d m) (fun w ↦ do
      let c ← $ᵗ Recycle.Coins N M
      let f ← ProbComp.sampleIID M (UniformInterval.sample q R rounds)
      trial a g p E D h c i (offsetAt g p E b B U y f + (0,unitAt i (-v))) w) := by
  unfold score
  rw [bind_assoc]
  congr 1
  apply probOutput_congr rfl
  rw [← joint_law χ a h]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  apply congrArg evalDist
  simp only [TableGame.compile,Recycle.generate,Recycle.assemble,NoiseFlooding.flood,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  congr 1
  funext c
  congr 1
  funext f
  simp only [Block.read,liftObserver,MaskCell.test,readView_storeTranscript,← exterior_eq,
    trial,Shared.read,project,offsetAt,combineSample,assembled,inject,perturb]
  apply congrArg D
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · simp only [Reorder.Block.Fixed.pad,Prod.fst_add,add_zero,add_assoc]
  have hn : unitAt i (-v) = -unitAt i v := by
    funext u
    by_cases h : u = i <;> simp [unitAt,h]
  simp only [Reorder.Block.Fixed.pad,Prod.snd_add,hn]
  unfold unitAt
  abel


def Controlled (β : ℝ) : Prop :=
  ∀ (t : Recycle.Coins N M) (i : Fin M) (z : Out) (v : ZMod q),
    expectation (Pair.instanceDraw d m χ) (fun x ↦
      |response χ a g p E D (Fin.castLE h) (0,Triangle.signal a x.1) t i z v x|) ≤ β

variable {β : ℝ}

theorem fixed_test (hb : Controlled χ a g p E D h β) :
    |score X (Block.read g p (MaskCell.test g p D U y) E b B) -
      score X (fun Y ↦ Block.read g p (MaskCell.test g p D U y) E b B (perturb g p i v Y))| ≤ β := by
  have hz (Y : Raw M) : perturb g p i 0 Y = Y := by
    simp [perturb,show (fun _ : Fin M ↦ (0 : ZMod q)) = 0 from rfl]
  have he := staged_score χ a g p E D h i R rounds b B U y 0
  simp only [hz] at he
  rw [he,staged_score χ a g p E D h i R rounds b B U y v]
  apply mix_bound
  intro c
  apply mix_bound
  intro f
  have hu : unitAt i (-(0 : ZMod q)) = 0 := by ext; simp [unitAt]
  rw [hu,show ((0,0) : Out) = 0 from rfl,add_zero]
  exact trial_bound χ a g p E D h c i _ (-v) β (hb c i _ _)

variable [NeZero (errorCount g n p)]
open Interaction

theorem observed (hb : Controlled χ a g p E D h β) (hp : 0 ≤ β) :
    |score X (Block.read g p (observer g p D) E b B) -
      score X (fun Y ↦ Block.read g p (observer g p D) E b B (perturb g p i v Y))| ≤ β := by
  unfold Block.read liftObserver observer Color.mix
  apply mix_bound
  intro j
  simp only [stage,Complement.Single.gate,Color.mix]
  apply mix_bound
  intro u
  split
  · unfold uniformTest
    apply mix_bound
    intro S
    unfold averaged Color.mix
    apply mix_bound
    intro w
    exact fixed_test χ a g p E D h i R rounds b B S.val w v hb
  · simpa using hp

theorem contrast (hb : Controlled χ a g p E D h β) (hp : 0 ≤ β) :
    |contrastAt R rounds E a g p χ i v (Block.read g p (observer g p D) E b B)| ≤ β := by
  rw [contrastAt,delta_signed,delta,delta,cancel R rounds E a g p χ i v]
  simp only [pow_zero,one_mul]
  convert observed χ a g p E D h i R rounds b B v hb hp using 2
  ring

theorem gap_le (hd : d < n) (hp : 0 ≤ β)
    (hb : ∀ e : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled χ a g p e D h β) :
    |TableGame.gap R rounds a g p χ D hd| ≤ β := by
  unfold TableGame.gap
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  cases (jointLayout g n p).coordinate u with
  | none => simpa using hp
  | some r =>
    simp only [Option.elim_some,average]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun Y _ ↦ ?_)
    exact contrast χ a g p _ D h u R rounds _ Y _ (hb _) hp


end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Shared.Compose

local instance count_pos (k : ℕ) : NeZero (errorCount (native k) (dimension k) (publicSamples k)) :=
  ⟨by unfold errorCount publicSamples; omega⟩

variable {r : ℕ → ℕ} (P : Polynomial ℕ)

/-- The remaining one-sided gain estimate. All choices precede the joint draw. -/
def GainBound (hr : ∀ k, r k ≤ dimension k) (h : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ S : Finset (Fin (r k)), S.card + h k < r k → ∀ L : TableAt r k,
          Reach (cutoff k) S L → ∃ j ∉ S, ∃ b,
            gain (cutoff k) (narrow k) G S L j b ≤ δ k

theorem remaining_negligible (lt : ∀ k, r k < dimension k) (hl : Hard r)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (progress : GainBound P (fun k ↦ (lt k).le) h δ)
    (A : ∀ k, ViewObserver k) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal |remaining lt A k|) := by
  obtain ⟨η,he,hu⟩ := full_response P (fun k ↦ (lt k).le) hl h Q hq δ hδ progress
  refine negligible_of_le ?_ he
  intro k
  have hp := le_max_right (η k) 0
  have hb := gap_le (narrow k) (cutoff k) (native k) (publicSamples k) (A k)
    (enough k (lt k).le) (wideRadius k) (retries k) (lt k) hp
    (fun e c j v w ↦ (hu k (A k) (hd k) e c j v w).trans (le_max_left _ _))
  simpa [remaining,ENNReal.ofReal_max] using ENNReal.ofReal_le_ofReal hb

/-- Conditional security of the original fresh stored GSW key with its public rows. -/
theorem circular_of_gain (hl : Hard Reorder.Block.cubic)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (progress : GainBound P (fun k ↦ (cubic_lt k).le) h δ)
    (A : ∀ k, ViewObserver k) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) :=
  (TableGame.cubic_iff A hd hl).mpr
    (remaining_negligible P cubic_lt hl h Q hq δ hδ progress A hd)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge
