import FormalProof4FHE.LWE.GSWOneCircularLevelRegressionSecurity

/-! # Copying one half-modulus message into many output positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Recycle (encode)
open FreeSet (aux)
open TriangleShuffle (masks)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (change)

open Recycle (mix recycle mix_bound encode_mix)

/-! ## One reserved row in a binary subset sum -/

section

variable {r m : ℕ} {G : Type} [AddCommGroup G]

noncomputable def other (c : Fin r) : Fin (r-1) ≃ {i // i ≠ c} :=
  (Fintype.equivFinOfCardEq (by
    change Fintype.card {i : Fin r // ¬i = c} = r-1
    rw [Fintype.card_subtype_compl]
    simp)).symm

noncomputable def split (c : Fin r) (V : Type) :
    (Fin r → V) ≃ V × (Fin (r-1) → V) :=
  (Equiv.piSplitAt c (fun _ ↦ V)).trans
    (Equiv.prodCongr (Equiv.refl V) ((other c).symm.arrowCongr (Equiv.refl V)))

theorem split_eq (c : Fin r) (V : Type) (a : Fin r → V) :
    split c V a = (a c,fun i ↦ a (other c i)) := rfl

noncomputable def matrix (c : Fin r) (U : Finset (Fin m)) (t : Recycle.Coins (r-1) m) :
    Recycle.Coins r m := fun j ↦ (split c Bool).symm (decide (j ∈ U),t j)

def copy (U : Finset (Fin m)) (x : G) : Fin m → G := fun j ↦ if j ∈ U then x else 0

theorem sum_split (c : Fin r) (a : Fin r → G) :
    ∑ i, a i = a c + ∑ i, a (other c i) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i = c),
    (other c).sum_comp (fun i ↦ a i.val)]
  simp

theorem mix (c : Fin r) (U : Finset (Fin m)) (t : Recycle.Coins (r-1) m) (a : Fin r → G) :
    Recycle.mix a (matrix c U t) = copy U (a c) + Recycle.mix (split c G a).2 t := by
  funext j
  have ht := (split c Bool).apply_symm_apply (decide (j ∈ U),t j)
  change split c Bool (matrix c U t j) = _ at ht
  rw [split_eq,Prod.mk.injEq] at ht
  simp only [copy,Pi.add_apply,Recycle.mix,LeftoverHash.binarySubsetSum,split_eq]
  rw [sum_split c,ht.1]
  simp only [decide_eq_true_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [congrFun ht.2 i])

end

section

variable {r m : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]

theorem masks (c : Fin r) (U : Finset (Fin m)) (K : (Fin m → G) → ℝ)
    {v : ℝ} (h : ∀ a, |K a| ≤ v) :
    (𝔼 a : Fin r → G, 𝔼 t : Recycle.Coins (r-1) m, K (Recycle.mix a (matrix c U t))) ≤
      (𝔼 b, K b) + 2*v*(𝔼 y : Fin (r-1) → G, RecycleVariance.error m y) := by
  have hv : 0 ≤ v := (abs_nonneg _).trans (h 0)
  simp only [mix]
  refine le_trans (b := 𝔼 xy : G × (Fin (r-1) → G), 𝔼 t : Recycle.Coins (r-1) m,
    K (copy U xy.1 + Recycle.mix xy.2 t)) (le_of_eq ?_) ?_
  · exact Fintype.expect_equiv (split c G) _ _ fun _ ↦ rfl
  rw [NativePad.avg_prod]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [Finset.mul_expect,← Finset.expect_const (ι := Fin (r-1) → G)
    Finset.univ_nonempty (𝔼 b, K b),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  have hh := (abs_expectation_sub_le_two_mul_bound_mul_tvDist
    (Recycle.mix y <$> ($ᵗ Recycle.Coins (r-1) m)) ($ᵗ (Fin m → G))
    (fun b ↦ K (copy U x + b)) v (fun b ↦ h _)).trans
      (mul_le_mul_of_nonneg_left (RecycleVariance.tv y) (by positivity))
  simp only [map_eq_bind_pure_comp,Function.comp_def,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at hh
  have he : (𝔼 b, K (copy U x + b)) = 𝔼 b, K b :=
    Fintype.expect_equiv (Equiv.addLeft (copy U x)) _ _ fun _ ↦ rfl
  rw [he] at hh
  exact sub_le_iff_le_add'.mp (abs_le.mp hh).2

end

section

variable {r m : ℕ} {G : Type} [AddCommGroup G]

theorem marked (c : Fin r) (U : Finset (Fin m)) (t : Recycle.Coins (r-1) m) (x : G) :
    Recycle.mix (copy {c} x) (matrix c U t) = copy U x := by
  rw [mix,split_eq]
  have he (i : Fin (r-1)) : copy {c} x (other c i).val = 0 := by
    simp [copy,(other c i).property]
  funext j
  simp [Pi.add_apply,he,Recycle.mix,LeftoverHash.binarySubsetSum,show copy {c} x c = x by simp [copy]]

end

/-! ## Copying the half-modulus bit and bounding the accumulated error -/

section
variable (k z m : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Masks" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k))
  (Nat.choose (aux k) 2)
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "χ" => UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)
local notation "Y" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m
local notation "Ty" => Recycle.Table (Recycle.Vec (modulus (FreeSet.index k)) (aux k)) m
local notation "Ry" => Fin m → ZMod (modulus (FreeSet.index k))
local notation "D₀" => WideCenter.room k
local notation "η" => UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.room k)
local notation "C₀" => Recycle.Coins (Nat.choose (aux k) 2 - 1) m
local notation "Sel" => Finset (Fin m)
local notation "λ₀" => WideCenter.radius k

def delta (b : Bool) : R := if b then BitScale.half k else 0

noncomputable def expand (c : Col) (U : Sel) (t : C₀) (e : Ry) (X : Tr) : Y :=
  recycle X (matrix c U t) + (0,e)

def ideal (s : Ks) (U : Sel) (b : Bool) (a : Ty) (e : Ry) : Y :=
  encode (binaryEmbed s) a (copy U (delta k b) + e)

theorem translate (s : Ks) (c : Col) (b : Bool) (a : Masks) (f : Ys) :
    BitScale.input k {c} b (encode (binaryEmbed s) a f) =
    encode (binaryEmbed s) a (f + copy {c} (delta k b)) := by
  have he : BitScale.message k {c} b = copy {c} (delta k b) := by
    funext i
    cases b <;> simp [BitScale.message,copy,delta]
  simp only [BitScale.input,encode,Recycle.batch,he,add_assoc]

theorem output (s : Ks) (c : Col) (b : Bool) (a : Masks) (f : Ys) (U : Sel) (t : C₀) (e : Ry) :
    expand k m c U t e (BitScale.input k {c} b (encode (binaryEmbed s) a f)) =
      ideal k m s U b (Recycle.mix a (matrix c U t)) (Recycle.mix f (matrix c U t) + e) := by
  rw [expand,translate,encode_mix,HelperEntropy.mix_add,marked]
  apply Prod.ext
  · simp [ideal,encode,Recycle.batch]
  simp only [ideal,encode,Recycle.batch,Prod.snd_add]
  abel

theorem supported (f : Ys) (hf : f ∈ support (ProbComp.sampleIID n χ)) (i : Col) :
    (mag (f i)).natAbs ≤ λ₀ := by
  have h := TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i
  simp only [UniformInterval.draw,support_map,Set.mem_image] at h
  obtain ⟨j,_,he⟩ := h
  rw [← he]
  exact UniformInterval.value_centered_bound _ _ _

noncomputable def loss := (m:ℝ) * (((n*λ₀:ℕ):ℝ) / (2*(D₀:ℝ) + 1))

theorem smudge (c : Col) (U : Sel) (t : C₀) (f : Ys) (hf : f ∈ support (ProbComp.sampleIID n χ)) :
    tvDist ((fun e ↦ Recycle.mix f (matrix c U t) + e) <$> ProbComp.sampleIID m η)
      (ProbComp.sampleIID m η) ≤ loss k m := by
  have he (i : Fin m) :=
    mix_bound f λ₀ (supported k f hf) (matrix c U t) i
  refine (FiniteProduct.tvDist_add_fin_mOfFn_le_sum m η (Recycle.mix f (matrix c U t))).trans ?_
  refine le_trans (b := ∑ _ : Fin m, (((n*λ₀:ℕ):ℝ) / (2*(D₀:ℝ) + 1))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.shift_le_centered _ _ _).trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (he i)) (by positivity)
  simp [loss]

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
