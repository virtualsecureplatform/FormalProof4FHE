import FormalProof4FHE.LWE.GSWOneCircularSplitMeanSecurity

/-! # A uniform calculation on the selected mask bits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitDigits
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)

open DigitSlice (maskAt draw)
open RowColumn (branch compressed)
open BitPlane (table)

open DigitPanel (entry board)
open PanelBlock (prior outside mix cut allowance marked)
open RowChoices (charge charge_nn)

open PairRows (order)
open LocalPanels (reserve free matrix)
open NativeHints (expose)
open PanelBlock (internal)

open DigitPanel (randomize)
open LocalPanels (displaced)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

open LocalAverage (localMean mean)
open DigitPanel (probe_mean)

open SplitKey (Same vary cell)
open OrientationResidual (Dialogue stop stop_random stop_le stop_sub excess)

open IntervalBits (bitAt)
open SplitMean (point)

/-! ## Toggling the private bits in a stored raw mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)

variable (U : Finset (Fin (dimension k)))

variable (c : Fin (count k)) (l : ℕ)
local notation "Priv" => Subtype (fun i ↦ i ∈ U) → Bool

/-- Toggle exactly the selected bits indicated by x. -/
def turn (A : Mask) (x : Ks) : Mask :=
  Matrix.of fun i a ↦ if i ∈ U ∧ a = c then
    A i a + BitPlane.step k l (bitAt k (A i a) l) (x i) else A i a

def read (A : Mask) : Priv := fun i ↦ bitAt k (A i c) l

theorem read_turn (hl : l < W) (A : Mask) (x : Ks) (i : ↥U) :
    read k U c l (turn k U c l A x) i =
      if x i then !(read k U c l A i) else read k U c l A i := by
  simp only [read,turn,Matrix.of_apply]
  cases hx : x i
  · simp [BitPlane.step]
  cases he : bitAt k (A i c) l
  · simp [BitPlane.step,IntervalBits.toggle k _ hl,he]
  simp [BitPlane.step,← sub_eq_add_neg,BitPlane.cold k _ hl he]

theorem same (hl : l < W) (A : Mask) (x : Ks) : Same k U c l A (turn k U c l A x) := by
  intro i a t h
  rw [turn,Matrix.of_apply]
  split
  · rename_i hh
    exact (BitPlane.keep k _ _ hl t.isLt (fun he ↦ h ⟨hh.1,hh.2,he⟩)).symm
  rfl

theorem varying (hl : l < W) (A : Mask) (u : V) (w x : Ks) :
    vary k U c l A u w x =
      turn k U c l (vary k U c l A u w (fun _ ↦ false)) x := by
  ext i a
  by_cases hc : a = c
  · subst a
    by_cases hi : i ∈ U
    · simp only [turn,Matrix.of_apply,hi,and_self,ite_true,vary,BitPlane.table,
        Matrix.add_apply,maskAt,BitPlane.signed,Pi.single_eq_same,PanelBlock.mix,← add_assoc]
      simp [BitPlane.step,BitPlane.upper k _ _ hl]
    simp [turn,hi,vary,BitPlane.table,maskAt,BitPlane.signed,PanelBlock.mix]
  simp [turn,hc,vary,BitPlane.table,maskAt]

theorem inj (hl : l < W) (A : Mask) :
    Function.Injective fun x ↦ (read k U c l (turn k U c l A x),record k U x) := by
  intro x y h
  funext i
  by_cases hi : i ∈ U
  · have he := congrFun (congrArg Prod.fst h) ⟨i,hi⟩
    simp only [read_turn k U c l hl] at he
    cases hx : x i <;> cases hy : y i <;>
      cases hv : read k U c l A ⟨i,hi⟩ <;> simp [hx,hy,hv] at *
  exact congrFun (congrArg Prod.snd h) ⟨i,Finset.mem_compl.mpr hi⟩

theorem vector_card : Fintype.card (Priv) = 2^U.card := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

theorem vector_mean (hl : l < W) (A : Mask) (g : (Priv) → ℝ) :
    (𝔼 x, g (read k U c l (turn k U c l A x))) = 𝔼 b, g b := by
  let e := fun x ↦ (read k U c l (turn k U c l A x),record k U x)
  have h : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj k U c l hl A,?_⟩
    rw [Fintype.card_prod,vector_card]
    have hu : U.card ≤ N := by simpa using U.card_le_univ
    simp only [Bits,Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,
      Finset.card_compl,← pow_add,Nat.add_sub_of_le hu]
  let F := fun p : (Priv) × Label k U ↦ g p.1
  have ht := Fintype.expect_equiv (Equiv.ofBijective e h) (fun x ↦ g (e x).1) F (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at ht
  simpa only [F,e,Finset.expect_const Finset.univ_nonempty] using ht

end

/-! ## A count of exceptional private bit patterns -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "W" => width k
local notation "Order" => Equiv.Perm (Fin (count k))

variable (U : Finset (Fin (dimension k)))

variable (c : Fin (count k)) (l : ℕ)
local notation "Priv" => Subtype (fun i ↦ i ∈ U) → Bool

def Few (e : Obs → ℝ) (h : ℕ) :=
  (∀ X, e X ≤ 1) ∧ ∀ (A : Mask) (b : Y), ∃ S : Finset (Priv),
    S.card * 2^h ≤ 2^U.card ∧
    ∀ B, Same k U c l A B → read k U c l B ∉ S → e (B,b) ≤ 0

theorem count_patterns (S : Finset (Priv)) {h : ℕ} (hs : S.card * 2^h ≤ 2^U.card) :
    (𝔼 v : (Priv), if v ∈ S then (1:ℝ) else 0) ≤ (1/2:ℝ)^h := by
  rw [Fintype.expect_eq_sum_div_card,vector_card,← Finset.sum_filter]
  have he : Finset.univ.filter (fun i ↦ i ∈ S) = S := by ext; simp
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one,div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hs

theorem typical (hl : l < W) {e : Obs → ℝ} {h : ℕ} (he : Few k U c l e h)
    (A : Mask) (b : Y) : (𝔼 x, e (turn k U c l A x,b)) ≤ (1/2:ℝ)^h := by
  obtain ⟨S,hs,hf⟩ := he.2 A b
  let g := fun v ↦ if v ∈ S then (1:ℝ) else 0
  refine le_trans ?_ ((vector_mean k U c l hl A g).trans_le (count_patterns k U S hs))
  refine Finset.expect_le_expect fun x _ ↦ ?_
  dsimp only [g]
  split
  · exact he.1 _
  exact hf _ (same k U c l hl A x) ‹_›

def Average (e : Obs → ℝ) (δ : ℝ) :=
  ∀ (A : Mask) (b : Y), (𝔼 x, e (turn k U c l A x,b)) ≤ δ

theorem rare (hl : l < W) {e : Obs → ℝ} {δ : ℝ} (he : Average k U c l e δ)
    (σ : Order) (d : ℕ) : SplitMean.Rare k U σ c l d e δ := by
  refine SplitMean.uniform k U σ c l d fun X u w t ↦ ?_
  refine le_trans ?_ (he (vary k U c l X.1 u w (fun _ ↦ false)) (X.2 + upperPart k U t))
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [point,varying k U c l hl X.1 u w x]

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitDigits
