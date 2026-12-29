import FormalProof4FHE.LWE.GSWOneCircularSecretFilterOffset

/-! # Composing single changes of the high response words -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretFilter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open ActiveSet (Full)
open IntervalDepth (observe)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open IntervalBits (loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeShift (shifted shifted_gates shift_ideal)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open IntervalDepth (real_law real_signal)

/-! ## Fixed signed shifts of individual high response words -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Col" => Fin (count k)

local notation "w" => width (FreeSet.index k)

local notation "R" => ZMod (modulus k)
def At (A : Rows) (c : Col) (v : R) :=
  ∃ (i j : I) (l : Fin W), i ∈ A ∧ j ∈ A ∧ i ≠ j ∧
    c = levelRow k (i,j.succ) l ∧ (v = 2^l.val ∨ v = -(2^l.val))

theorem supported (a : Ks) (A : Rows) (c : Col) (h : (-SparseClique.shift k a A) c ≠ 0) :
    At k A c ((-SparseClique.shift k a A) c) := by
  simp only [Pi.neg_apply] at h ⊢
  revert h
  apply NativePad.columns k (P := fun j ↦ -(SparseClique.shift k a A j) ≠ 0 →
    At k A j (-(SparseClique.shift k a A j))) _ _ c
  · intro i
    simp [SparseClique.fixed_public]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [SparseClique.fixed_first]
  | succ j =>
    rw [SparseClique.pair]
    split
    next he =>
      intro _
      refine ⟨i,j,l,he.2.1,he.2.2,he.1,rfl,?_⟩
      cases a i <;> cases a j <;> simp [SparseClique.sign]
    simp

theorem depends (A : Rows) (a b : Ks) (h : ∀ i ∈ A, a i = b i) :
    -SparseClique.shift k a A = -SparseClique.shift k b A := by
  have he : SparseClique.direction q a A = SparseClique.direction q b A := by
    funext i
    by_cases hi : i ∈ A
    · simp [SparseClique.direction,hi,h i hi]
    simp [SparseClique.direction,hi]
  simp [SparseClique.shift,he]

def Tests (f : offer) (A : Rows) (δ : ℝ) :=
  ∀ (i j : I) (l : Fin W), i ∈ A → j ∈ A → i ≠ j → W-w ≤ l.val →
    ∀ z : Obs, |translated k f z -
      translated k f (z + (0,Pi.single (levelRow k (i,j.succ) l) ((2:R)^l.val)))| ≤ δ

theorem reverse (f : offer) (z : Obs) (c : Col) (v : R) {δ : ℝ}
    (h : ∀ y : Obs, |translated k f y - translated k f (y+(0,Pi.single c v))| ≤ δ) :
    |translated k f z - translated k f (z+(0,Pi.single c (-v)))| ≤ δ := by
  have he : ((0,Pi.single c (-v)) : Obs) = -(0,Pi.single c v) := by
    simp [Pi.single_neg]
  rw [he,abs_sub_comm]
  let y : Obs := (0,Pi.single c v)
  have hh := h (z + -y)
  change |translated k f (z + -y) - translated k f (z + -y + y)| ≤ δ at hh
  rw [add_assoc,neg_add_cancel,add_zero] at hh
  exact hh

theorem lower (f : offer) (c : Col) (l : ℕ) (hl : l < W-w) (z : Obs) :
    |translated k f z - translated k f (z + (0,Pi.single c ((2:R)^l)))| ≤ loss k w := by
  let v : Y := Pi.single c ((2:R)^l)
  have hb (j : Col) : (LatticeCrypto.centeredRepr (v j)).natAbs ≤ 2^(W-w) := by
    by_cases hj : j = c
    · subst j
      rw [show v c = (↑(2^l:ℕ):R) by simp [v]]
      exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
        (Nat.pow_le_pow_right (by decide) hl.le)
    rw [show v j = (↑(0:ℕ):R) by simp [v,hj]]
    exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  rw [← diff]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro s _
  unfold bias
  rw [abs_sub_comm,IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro X
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* X)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ hb (fun b ↦ f (storeTranscript g (n := N) (p := pub) (X,b))))

theorem one (f : offer) (A : Rows) {δ : ℝ} (ht : Tests k f A δ)
    (c : Col) (v : R) (h : At k A c v) (z : Obs) :
    |translated k f z - translated k f (z+(0,Pi.single c v))| ≤ max δ (loss k w) := by
  obtain ⟨i,j,l,hi,hj,hne,rfl,hv⟩ := h
  have hh (y : Obs) :
      |translated k f y -
        translated k f (y+(0,Pi.single (levelRow k (i,j.succ) l) ((2:R)^l.val)))| ≤
          max δ (loss k w) := by
    rcases le_or_gt (W-w) l.val with hl|hl
    · exact (ht i j l hi hj hne hl y).trans (le_max_left _ _)
    exact (lower k f _ _ hl y).trans (le_max_right _ _)
  rcases hv with rfl|rfl
  · exact hh z
  exact reverse k f z _ _ hh

end

/-! ## Composing individual response bounds -/

section

theorem telescope {α R : Type} [DecidableEq α] [AddCommGroup R] (G : (α → R) → ℝ)
    (x : α → R) (T : Finset α) {δ : ℝ}
    (h : ∀ i ∈ T, ∀ z : α → R, |G z - G (z + Pi.single i (x i))| ≤ δ) :
    |G 0 - G (∑ i ∈ T, Pi.single i (x i))| ≤ T.card * δ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    let v := ∑ j ∈ T, Pi.single j (x j)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,Finset.sum_insert hi,
      add_comm (Pi.single i (x i) : α → R)]
    exact (abs_sub_le _ (G v) _).trans (add_le_add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self _ _) v))

theorem finite {α R : Type} [DecidableEq α] [AddCommGroup R] (G : (α → R) → ℝ)
    (x : α → R) (T : Finset α) (hx : ∀ i, x i ≠ 0 → i ∈ T) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i, x i ≠ 0 → ∀ z : α → R, |G z - G (z + Pi.single i (x i))| ≤ δ) :
    |G 0 - G x| ≤ T.card * δ := by
  have he : ∑ i ∈ T, Pi.single i (x i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    intro hj
    simp [not_imp_comm.mp (hx j) hj]
  have hh := telescope G x T (δ := δ) (by
    intro i _ z
    by_cases hne : x i = 0
    · simpa [hne] using hd
    exact h i hne z)
  rwa [he] at hh

section

variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "m" => FreeSet.amount k

local notation "w" => width (FreeSet.index k)

theorem sum (f : offer) (A : Rows) {δ : ℝ} (hd : 0 ≤ δ) (ht : Tests k f A δ) (a : Ks) :
    Uniform k f (fun _ ↦ -SparseClique.shift k a A)
      ((A.card:ℝ)^2 * W * max δ (loss k w)) := by
  let T := ((A ×ˢ A) ×ˢ (Finset.univ : Finset (Fin W))).image
    (fun p ↦ levelRow k (p.1.1,p.1.2.succ) p.2)
  let x : Y := -SparseClique.shift k a A
  have hx : ∀ i, x i ≠ 0 → i ∈ T := by
    intro c h
    obtain ⟨i,j,l,hi,hj,_,rfl,_⟩ := supported k a A c h
    exact Finset.mem_image.mpr ⟨((i,j),l),by simp [hi,hj],rfl⟩
  intro z
  have hp : 0 ≤ max δ (loss k w) := hd.trans (le_max_left _ _)
  have hh := finite (fun v ↦ translated k f (z+(0,v))) x T hx hp (by
    intro c hc y
    have h := one k f A ht c _ (supported k a A c hc) (z+(0,y))
    simpa only [add_assoc,Prod.mk_add_mk,add_zero] using h)
  rw [diff]
  change |translated k f z - translated k f (z+(0,x))| ≤ _
  have ht' : (T.card:ℝ) ≤ (A.card:ℝ)^2 * W := by
    have hu : T.card ≤ A.card^2*W := by
      exact Finset.card_image_le.trans (by simp [pow_two])
    exact_mod_cast hu
  simp only [Prod.mk_zero_zero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ht' hp)

open IntervalFifteen (remainder center offset_center)

theorem signed (s : Ks) (A : Rows) :
    remainder k s (FreeSet.move A s) = SparseClique.shift k s A := by
  unfold IntervalFifteen.remainder SparseClique.shift
  apply congrArg (fun v ↦ Worst.PublicRelation.Lifted.gadgetBlock k *ᵥ SparseClique.cross k v)
  funext i
  by_cases hi : i ∈ A <;> cases hs : s i <;>
    simp [FreeSet.move,FreshSphere.flip,hi,binaryEmbed,hs,SparseClique.direction,SparseClique.sign]

noncomputable def cost (δ : ℝ) := (2:ℝ)^m * ((m:ℝ)^2 * W * max δ (loss k w))

theorem comparison (f : offer) {A : Rows} (ha : A.card = m) {δ : ℝ} (hd : 0 ≤ δ)
    (ht : Tests k f A δ) :
    |score realView f - 𝔼 s, value k µ f s (center k (FreeSet.move A s))| ≤ cost k δ := by
  have hh := localize k f A _ (depends k A) (sum k f A hd ht) 0
  rw [ha] at hh
  rw [real_law,← Finset.expect_sub_distrib]
  refine le_trans (le_of_eq ?_) hh
  refine congrArg abs (Finset.expect_congr rfl ?_)
  intro s _
  rw [real_signal,value,NativeParity.offset_run,offset_center,signed]
  unfold bias IntervalDepth.observe
  simp [offset,sub_eq_add_neg]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretFilter
