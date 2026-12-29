import FormalProof4FHE.LWE.GSWOneCircularVertexHintHarmonic

/-! # Randomizing just the vertex bits of the binary hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint atCoins related independent)
open HintBatches (SmallAt gap fair)

open HintCycles (triangles)

/-! ## A common hint with all triangle parities preserved -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

def rotate (x : Ks) (D : Both) : Both := fun h ↦ D (hint k x h)

theorem small {a : ℕ} (x : Ks) {D : Both} (hd : SmallAt k D a) :
    SmallAt k (rotate k x D) a := fun _ ↦ hd _

theorem combine (x s : Ks) (t : Rows) :
    hint k x (hint k s t) = hint k (Parity.combine s x) t := by
  funext c
  simp only [HintCycles.entry,Parity.combine,Bool.xor_assoc]
  rw [Bool.xor_left_comm (s (Half.pair c).2) (x (Half.pair c).1)]

theorem preserve (a : I) (x s : Ks) (t : Rows) :
    triangles k a (hint k x (hint k s t)) = triangles k a (hint k s t) :=
  HintCycles.invariant k a x _

theorem rotate_zero (D : Both) : rotate k (fun _ ↦ false) D = D := by
  funext h
  refine congrArg D (funext fun c ↦ ?_)
  simp [HintCycles.entry]

theorem exchange (x s : Ks) (D : Both) :
    rotate k x (rotate k s D) = rotate k (Parity.combine x s) D := by
  funext h
  exact congrArg D (combine k s x h)

noncomputable def rate (D : Both) (x : Ks) := related k (rotate k x D)

noncomputable def fresh (D : Both) := 𝔼 x, rate k D x

theorem reindex (s : Ks) (t : Rows) (D : Both) :
    (𝔼 x, atCoins k s t (hint k s t) (rotate k x D)) =
      𝔼 x, atCoins k s t (hint k x t) D := by
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun x ↦ ?_
  unfold atCoins rotate
  rw [combine]
  rfl

theorem fresh_eq (D : Both) :
    fresh k D = 𝔼 t, 𝔼 x, 𝔼 s, atCoins k s t (hint k x t) D := by
  unfold fresh rate related
  conv_rhs =>
    arg 2
    ext
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun t _ ↦ reindex k s t D

theorem reference (D : Both) :
    HintBatches.reference k D = 𝔼 t, 𝔼 x, 𝔼 _s : Ks, fair (D (hint k x t)) := by
  simp only [Finset.expect_const Finset.univ_nonempty]
  conv_rhs => rw [Finset.expect_comm]
  simp only [PairSyndrome.fresh k _ (fun h ↦ fair (D h)),
    Finset.expect_const Finset.univ_nonempty,HintBatches.reference]

theorem baseline {D : Both} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    |fresh k D - HintBatches.reference k D| ≤ δ := by
  rw [fresh_eq,reference]
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (HintRank.column k (P := P) hf hc t x)

end

/-! ## Comparing a single hidden flip to full resampling of the vertex string -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "origin" => (fun _ : Fin (aux k) ↦ false)
local notation "charge" δ:arg => ((aux k : ℕ) : ℝ)^2 * δ

noncomputable def jump (D : Both) := |related k D - step (rate k D) origin|

noncomputable def resample (D : Both) := |related k D - fresh k D|

theorem unchanged (x : Ks) (D : Both) : independent k (rotate k x D) = independent k D := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact PairSyndrome.fresh k x (fun h ↦ 𝔼 t, atCoins k s t h D)

theorem head (D : Both) : rate k D origin = related k D := by
  rw [rate,rotate_zero]

theorem shift (i : I) (x : Ks) (D : Both) :
    rate k (rotate k x D) (flip i origin) = rate k D (flip i x) := by
  have he : Parity.combine (flip i origin) x = flip i x := by
    funext j
    by_cases h : j = i <;> simp [Parity.combine, flip, h]
  rw [rate,exchange,he,rate]

theorem jump_eq (x : Ks) (D : Both) :
    jump k (rotate k x D) = |rate k D x - step (rate k D) x| := by
  simp only [jump,step,shift]
  rfl

theorem mixing {D : Both} {δ : ℝ} (hd : 0 ≤ δ)
    (hj : ∀ x, jump k (rotate k x D) ≤ δ) : resample k D ≤ charge δ := by
  have he := compare (rate k D) hd (fun x ↦ (jump_eq k x D) ▸ hj x) origin
  rw [head] at he
  exact he

theorem reverse (hn : 0 < d) {D : Both} {δ : ℝ}
    (hj : ∀ x, gap k (rotate k x D) ≤ δ) : jump k D ≤ δ+δ := by
  have h0 := hj origin
  rw [rotate_zero] at h0
  refine (abs_sub_le _ (independent k D) _).trans (add_le_add h0 ?_)
  have : Nonempty I := ⟨⟨0,hn⟩⟩
  unfold step
  rw [abs_sub_comm,← Finset.expect_const (ι := I) Finset.univ_nonempty (independent k D),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  simpa only [gap,unchanged,rate] using hj (flip i origin)

theorem close {D : Both} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    |gap k D - resample k D| ≤ δ+δ := by
  unfold gap resample
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_sub_le _ (HintBatches.reference k D) _).trans
    (add_le_add (baseline k (P := P) hf hc) ?_)
  rw [abs_sub_comm]
  exact (HintBatches.random_gap k D).trans (HintBatches.random_bound k (P := P) hf hc)

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexHint
