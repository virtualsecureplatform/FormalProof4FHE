import FormalProof4FHE.LWE.GSWOneCircularRowViewSecurity

/-! # Localizing the earlier products and the changing column to a block -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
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

/-! ## Conditioning the column increment outside a chosen set of coordinates -/

section

variable {n : ℕ} (U : Finset (Fin n))
local notation "Bs" => Bits n
local notation "Sq" => Bits n → Bits n → ℝ
local notation "Sg" s:arg x:arg => (Parity.walsh s x : ℝ)

def mix (x w : Bs) : Bs := fun i ↦ if i ∈ U then x i else w i

def cut (s : Bs) := mix U s (fun _ ↦ false)

def swap : Equiv.Perm (Bits n × Bits n) where
  toFun z := (mix U z.1 z.2,mix U z.2 z.1)
  invFun z := (mix U z.1 z.2,mix U z.2 z.1)
  left_inv z := Prod.ext (funext fun i ↦ by simp [mix]; split <;> simp_all)
    (funext fun i ↦ by simp [mix]; split <;> simp_all)
  right_inv z := Prod.ext (funext fun i ↦ by simp [mix]; split <;> simp_all)
    (funext fun i ↦ by simp [mix]; split <;> simp_all)

theorem average (f : Bs → ℝ) :
    (𝔼 x, f x) = 𝔼 w, 𝔼 x, f (mix U x w) := by
  rw [Finset.expect_comm]
  let g := fun z : Bs × Bs ↦ f z.1
  have e := Fintype.expect_equiv (swap U) (fun z ↦ g (swap U z)) g (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at e
  simpa only [swap,g,Equiv.coe_fn_mk,Finset.expect_const Finset.univ_nonempty] using e.symm

theorem signs (s x w : Bs) :
    Sg s (mix U x w) = Sg (cut U s) x * Sg s (mix U (fun _ ↦ false) w) := by
  simp only [Parity.walsh,Int.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [cut,mix,hi,Parity.bitSign]

theorem square (s : Bs) (f : Bs → ℝ) :
    (probe s f)^2 ≤ 𝔼 w, (probe (cut U s) (fun x ↦ f (mix U x w)))^2 := by
  unfold NativeDiagonal.probe
  rw [average U]
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine Finset.expect_le_expect fun w _ ↦ ?_
  have he (x : Bs) : Sg s (mix U x w) * f (mix U x w) =
      Sg (cut U s) x * f (mix U x w) * Sg s (mix U (fun _ ↦ false) w) := by
    rw [signs,mul_right_comm]
  simp only [he,← Finset.expect_mul,mul_pow]
  rcases Parity.unit s (mix U (fun _ ↦ false) w) with h|h <;> simp [h]

end

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "Sq" => Bits n → Bits n → ℝ

theorem restrict {L : Type} [Fintype L] (a : Bs → L) (U : L → Finset (Fin n))
    (hi : Function.Injective fun s ↦ (a s, cut (U (a s)) s))
    (F : Sq) (B : L → Bs → Sq)
    (he : ∀ s x w, F s (mix (U (a s)) x w) = B (a s) w (cut (U (a s)) s) x) :
    energy F ≤ 𝔼 w, ∑ l, energy (B l w) := by
  unfold NativeDiagonal.energy
  refine le_trans (Finset.sum_le_sum fun s _ ↦ square (U (a s)) s (F s)) ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun w _ ↦ ?_
  let g : L × Bs → ℝ := fun z ↦ (probe z.2 (B z.1 w z.2))^2
  let f := fun s ↦ (a s, cut (U (a s)) s)
  have hc : (∑ s, g (f s)) ≤ ∑ z, g z := by
    rw [← Finset.sum_image (f := g) (g := f) hi.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
  rw [Fintype.sum_prod_type] at hc
  simp only [he]
  exact hc

end

/-! ## Writing exterior products as an affine mask change -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (product gadgetBlock signal_product at_level)
open RowView (VariableColumn)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "T" => (@Finset.univ (Fin (dimension k)) _)

local notation "Col" => Fin (count k)

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))

local notation "Rows" => Finset (Fin (dimension k))

def internal (U : Rows) (d : Col) :=
  ∃ i j b, Active k d i j b ∧ i ∈ U ∧ j ∈ U

noncomputable def prior (σ : Order) (c : Col) (U : Rows) (s : Ks) : Y :=
  fun d ↦ if internal k U d then earlier k σ c s d else 0

noncomputable def outside (σ : Order) (c : Col) (U : Rows) (z : Label k U) : Mask :=
  let A := (gadgetBlock k * NativeHints.linear k U z).transpose
  Matrix.of fun i d ↦ if (σ.symm d).val < (σ.symm c).val ∧
    VariableColumn k d ∧ ¬internal k U d then A i d else 0

theorem same (σ : Order) (c : Col) (U : Rows) (s : Ks) :
    prior k σ c U (cut U s) = prior k σ c U s := by
  funext d
  simp only [prior,earlier,Pivotal.initial]
  split
  · rename_i h
    obtain ⟨i,j,b,⟨rfl,hne,_⟩,hi,hj⟩ := h
    simp only [NativeHints.upper_pair k T _ i j b (Finset.mem_univ _) (Finset.mem_univ _) hne]
    simp [cut,mix,hi,hj]
  rfl

theorem high_eq (s : Ks) (d : Col) (hd : VariableColumn k d) : high s d = sig s d := by
  obtain ⟨i,j,b,rfl,hne,hb⟩ := hd
  rw [NativeHints.upper_pair k T s i j b (Finset.mem_univ _) (Finset.mem_univ _) hne,
    ← signal_product,at_level]
  cases hs : s i <;> cases ht : s j <;>
    simp [product,Worst.PublicRelation.Lifted.factor,hs,ht,hb]

theorem split_earlier (σ : Order) (c : Col) (U : Rows) (s : Ks) :
    binaryEmbed s ᵥ* outside k σ c U (record k U s) + prior k σ c U s = earlier k σ c s := by
  funext d
  have hv : binaryEmbed s ᵥ* (gadgetBlock k * NativeHints.linear k U (record k U s)).transpose =
      body k U s := by
    rw [vecMul_transpose,NativeHints.body,NativeHints.proxy,mulVec_mulVec]
  have ho : (binaryEmbed s ᵥ* outside k σ c U (record k U s)) d =
      if (σ.symm d).val < (σ.symm c).val ∧ VariableColumn k d ∧ ¬internal k U d
      then body k U s d else 0 := by
    rw [← hv]
    split
    · rename_i h
      simp only [outside,Matrix.vecMul,Matrix.of_apply,ite_eq_left h]
    rename_i h
    simp only [outside,Matrix.vecMul,Matrix.of_apply,ite_eq_right h]
    simp
  rw [Pi.add_apply,ho,prior,earlier,Pivotal.initial]
  by_cases hu : internal k U d
  · simp [hu]
  by_cases ha : (σ.symm d).val < (σ.symm c).val
  · by_cases hd : VariableColumn k d
    · simp only [ha,hd,hu,not_false_eq_true,and_self,ite_true,ite_false,add_zero]
      rw [high_eq k s d hd]
      obtain ⟨i,j,b,hc⟩ := hd
      have h : ¬NativeHints.internal k U (i,j.succ) := by
        simp only [NativeHints.internal,Fin.cases_succ]
        exact fun w ↦ hu ⟨i,j,b,hc,w.1,w.2.1⟩
      exact hc.1.symm ▸ NativeHints.level_eq k U s (i,j.succ) b h
    simpa only [ha,hd,hu,false_and,and_false,ite_false,ite_true,add_zero] using
      ((Pivotal.support k d).resolve_right hd s).symm
  simp only [ha,hu,false_and,ite_false,add_zero]

theorem label_inj (U : Rows) :
    Function.Injective fun s ↦ (record k U s,cut U s) := by
  intro s t h
  funext i
  by_cases hi : i ∈ U
  · simpa [cut,mix,hi] using congrFun (congrArg Prod.snd h) i
  exact congrFun (congrArg Prod.fst h) ⟨i,Finset.mem_compl.mpr hi⟩

end

end

/-! ## Moving the earlier products before restricting the column comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "Order" => Equiv.Perm (Fin (count k))

local notation "Rows" => Finset (Fin (dimension k))

noncomputable def displaced (σ : Order) (c : Col) (p : I) (U : Rows) : Draw :=
  fun s ↦ row k p (prior k σ c U) s + (-(outside k σ c U (record k U s)),0)

theorem affine (D : offer) (s : Ks) (Z : Obs) (A : Mask) (v : Y) :
    score (testLaw s ((-A,0) + Z + (0,v))) D =
      score (testLaw s (Z + (0,binaryEmbed s ᵥ* A + v))) D := by
  have hm (X : Obs) : score (testLaw s X) D =
      observeBody k D s (binaryEmbed s ᵥ* (-X.1) + X.2) := by
    rw [NativeHints.translate_body,neg_neg]
  rw [hm,hm]
  simp only [Prod.fst_add,Prod.snd_add,zero_add,add_zero,neg_add,neg_neg,vecMul_add]
  refine congrArg (observeBody k D s) ?_
  abel

theorem restored (D : offer) (σ : Order) (c : Col) (p : I) (U : Rows) (s : Ks)
    (hs : s p = true) (Z : Obs) (y : RingK) :
    rate k D c s (displaced k σ c p U s + Z) y =
      price k D Z (fun t ↦ earlier k σ c t + Pi.single c y) s := by
  rw [displaced,add_assoc,RowColumn.on_row k D p s hs,affine,← add_assoc,
    split_earlier,RowColumn.price]

noncomputable def board (D : offer) (σ : Order) (c : Col) (p : I) (U : Rows)
    (l : ℕ) (X : Obs) (w : Ks) : Sq :=
  fun s x ↦ test k D (X + row k p (prior k σ c U) s + change k c l (mix U x w) 0)

theorem local_eq (D : offer) (σ : Order) (c : Col) (p : I) (U : Rows)
    (l : ℕ) (X : Obs) (s x w : Ks) :
    panel k D c l (displaced k σ c p U) X s (mix U x w) =
      board k D σ c p U l (X + (-(outside k σ c U (record k U s)),0)) w (cut U s) x := by
  simp only [RowColumn.panel,displaced,board,RowColumn.row,same]
  congr 2
  abel

def allowance (U : Rows) := U.card - Pivotal.cost k

theorem account (U : Rows) (hu : Pivotal.cost k ≤ U.card) :
    Fintype.card (Label k U) * 2^allowance k U = Pivotal.budget k := by
  have hn : U.card ≤ N := by simpa using U.card_le_univ
  simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,← pow_add,allowance,Pivotal.budget]
  congr 1
  omega

theorem flat (D : offer) (σ : Order) (c : Col) (p : I) (U : Rows)
    (hu : Pivotal.cost k ≤ U.card) (l : ℕ)
    (h : ∀ X w, energy (board k D σ c p U l X w) ≤ (2:ℝ)^allowance k U) :
    Flat k D c l (displaced k σ c p U) (Pivotal.budget k) := by
  intro X
  let B := fun (z : Label k U) w ↦ board k D σ c p U l (X + (-outside k σ c U z,0)) w
  refine (restrict (record k U) (fun _ ↦ U) (label_inj k U)
    _ B (local_eq k D σ c p U l X)).trans ?_
  refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_
  refine le_trans (Finset.sum_le_sum fun z _ ↦ h (X + (-outside k σ c U z,0)) w) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← account k U hu,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
