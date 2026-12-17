import FormalProof4FHE.LWE.GSWOneCircularMaskCellBalance

/-! # Randomized affine simulation by single mask entries -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.SingleCell
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic

section Finite
variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Edge" => Triangle.Index d
local notation "Tri" => Raw (d.choose 2)
variable (a : ℕ) (G : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)

def cell (e : Edge) : Tri := correction a e false true

omit [NeZero q] in
theorem cell_eq (e : Edge) :
    cell (q := q) a e =
      (fun r c ↦ if c = e ∧ r = (Half.pair e).2 then (2:ZMod q)^a else 0,0) := by
  ext r c <;> simp [cell,correction,ite_and]

noncomputable def drift (R : Graph d) (L : Tri) (e : Edge) : ℝ :=
  (bias χ (valueAt a G R L) .left e -
    bias χ (valueAt a G R (L + cell a e)) .left e) / 2

local notation "M" => mass χ a G

theorem step (R : Graph d) (L : Tri) (e : Edge) (he : e ∈ R) :
    M R L = drift χ a G (R.erase e) L e +
      (M (R.erase e) L + M (R.erase e) (L + cell a e)) / 2 := by
  have h0 : correction (q := q) a e true true = 0 := by
    ext <;> simp [correction]
  unfold drift bias valueAt mass cell
  rw [← SquaredBias.expectation_sub,← expectation_add]
  apply (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0))
  rw [mul_add,mul_div_cancel₀ _ (by norm_num),mul_div_cancel₀ _ (by norm_num),
    ← expectation_const_mul,← expectation_add]
  apply congrArg (expectation _)
  funext x
  have h := corner (q := q) a R L e he x.1 true true
  rw [h0,add_zero] at h
  rw [h,corner a R L e he]
  cases hu : x.1 (Half.pair e).1 <;> simp [sign,hu] <;> ring

/-- Each level averages the two outcomes of a fresh fair bit. -/
noncomputable def residual : List Edge → Graph d → Tri → ℝ
  | [], _, _ => 0
  | e :: es, R, L =>
    drift χ a G (R.erase e) L e +
      (residual es (R.erase e) L + residual es (R.erase e) (L + cell a e)) / 2

noncomputable def simulation : List Edge → Graph d → Tri → ℝ
  | [], R, L => mass χ a G R L
  | e :: es, R, L =>
    (simulation es (R.erase e) L + simulation es (R.erase e) (L + cell a e)) / 2

theorem exact_sum (es : List Edge) (hn : es.Nodup) (R : Graph d)
    (hr : es.toFinset ⊆ R) (L : Tri) :
    M R L = residual χ a G es R L + simulation χ a G es R L := by
  induction es generalizing R L with
  | nil => simp [simulation,residual]
  | cons e es ih =>
    simp only [List.nodup_cons,List.toFinset_cons,Finset.insert_subset_iff] at hn hr
    have ht : es.toFinset ⊆ R.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn.1 (List.mem_toFinset.mp hf),hr.2 hf⟩
    rw [step χ a G R L e hr.1,simulation,residual,ih hn.2 _ ht L,ih hn.2 _ ht (L + cell a e)]
    ring

theorem interval (es : List Edge) (R : Graph d) (L : Tri) (ε : ℝ)
    (hb : ∀ K, M (R \ es.toFinset) K ∈ Set.Icc 0 ε) :
    simulation χ a G es R L ∈ Set.Icc 0 ε := by
  induction es generalizing R L with
  | nil => simpa [simulation] using hb L
  | cons e es ih =>
    have h : R \ (e :: es).toFinset = R.erase e \ es.toFinset := by
      ext
      simp
      tauto
    rw [h] at hb
    obtain ⟨hu,hv⟩ := ih _ L hb
    obtain ⟨hw,hz⟩ := ih _ (L + cell a e) hb
    rw [simulation]
    constructor <;> linarith

end Finite

section Mask
variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Base" => BatchTranscript (ZMod q) d m
open Arithmetic GSWStoredSecurityView
variable {n : ℕ} (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin d ⊕ Fin (n-d) ≃ Fin n) (D : Observer g n p)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "Out" => BatchTranscript (ZMod q) n M

variable (j : Fin (d.choose 2) → Fin m)
  (L : BatchTranscript (ZMod q) d (d.choose 2))
  (t : Recycle.Coins (d.choose 2) (errorCount g n p)) (i : Fin (errorCount g n p))
  (z : BatchTranscript (ZMod q) n (errorCount g n p)) (y : ZMod q)

theorem mask (R : Graph d) (e : Triangle.Index d) (hj : Function.Injective j) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ sign .left e x.1 * (response χ a g p E D j (0,signal a R x.1 + payload L x.1) t i z y x)^2) =
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ sign .left e x.1 * (response χ a g p E D j (L.1, signal a R x.1 + L.2) t i z y x)^2) := by
  classical
  let V : Masks q d m := fun r ↦ Function.extend j (L.1 r) (fun _ ↦ 0)
  have hv (r u) : V r (j u) = L.1 r u := hj.extend_apply _ _ _
  have he (x : Bits d × Base) : Arithmetic.select j (0,signal a R x.1 + payload L x.1) (move V x).2 =
      Arithmetic.select j (L.1, signal a R x.1 + L.2) x.2 := by
    apply Prod.ext
    · ext r u
      simp [Arithmetic.select,move,hv]
    funext u
    have hm : vecMul (binaryEmbed x.1) V (j u) =
        vecMul (binaryEmbed x.1) L.1 u := by simp [vecMul,dotProduct,hv]
    simp only [Arithmetic.select,move,payload,Pi.add_apply,Pi.sub_apply,hm]
    abel
  conv_lhs => rw [← expectation_congr_evalDist (move_law χ V),expectation_map]
  apply congrArg (expectation _)
  funext x
  have hk (v : Out) : read a g p E D j (0,signal a R x.1 + payload L x.1) t i v (move V x).2 =
      read a g p E D j (L.1, signal a R x.1 + L.2) t i v x.2 := by
    funext u
    simp only [read,he]
  simp only [response,acceptance,show (move V x).1 = x.1 from rfl,hk]

end Mask

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Shared.Suffix

theorem uniform (P : Polynomial ℕ) (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ (R : Graph (blockSize k)) (es : List (Triangle.Index (blockSize k))),
          es.Nodup → es.toFinset ⊆ R → ¬ Difficult k (R \ es.toFinset) →
          ∀ L : TableAt blockSize k,
            mass (narrow k) (cutoff k) G R L -
              residual (narrow k) (cutoff k) G es R L ∈ Set.Icc 0 (η k) := by
  obtain ⟨η,hη,hu⟩ := sparse P hl
  refine ⟨η,hη,?_⟩
  intro k D hd E t i z y G R es hn hr hf L
  rw [exact_sum _ _ G es hn R hr L,add_sub_cancel_left]
  apply interval
  intro K
  refine ⟨?_,hu k D hd E t i z y _ hf K⟩
  unfold mass expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

open Shared.Compose

local instance count_pos (k : ℕ) : NeZero (errorCount (native k) (dimension k) (publicSamples k)) :=
  ⟨by unfold errorCount publicSamples; omega⟩

theorem circular {P : Polynomial ℕ} (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (hc : ∀ k (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∃ es : List (Triangle.Index (blockSize k)), es.Nodup ∧
          ¬ Difficult k (Finset.univ \ es.toFinset) ∧
          residual (narrow k) (cutoff k) G es Finset.univ 0 ≤ δ k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hs (k : ℕ) : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  have lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ blockSize k := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    refine le_trans ?_ (hs k)
    rw [Core.width_eq k (by omega)]
    unfold Reorder.Block.cubic scale
    nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]
  have hr := Suffix.raise hs (fun k ↦ (Suffix.fits k).le) hl
  refine (TableGame.circular_iff Suffix.fits A lo hd
    (IntervalCover.Circuit.hard_double.mpr
      (Dimension.raise_dimension (fun k ↦ (Suffix.fits k).le) hr))).mpr ?_
  obtain ⟨η,hη,hu⟩ := uniform P hl
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le ?_
    (negligible_add hδ hη))
  intro k
  let B := max (δ k + η k) 0
  have hp' : 0 ≤ B := le_max_right _ _
  have hgap : |remaining Suffix.fits A k| ≤ Real.sqrt B := by
    apply Bridge.gap_le (narrow k) (cutoff k) (native k) (publicSamples k) (A k)
      (enough k (Suffix.fits k).le) (wideRadius k) (retries k) (Suffix.fits k) (Real.sqrt_nonneg _)
    intro E t i z y
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (Suffix.fits k).le)
        (0,v) t i z y x)^2
    obtain ⟨es,hn,hf,hb⟩ := hc k E t i z y
    have h := (hu k (A k) (hd k) E t i z y Finset.univ es hn (Finset.subset_univ _) hf 0).2
    have ht : mass (narrow k) (cutoff k) G Finset.univ 0 ≤ B :=
      le_trans ((sub_le_iff_le_add'.mp h).trans (add_le_add_left hb _)) (le_max_left _ _)
    have hz (s : Bits (blockSize k)) : signal (q := modulus k) (cutoff k) Finset.univ s = Triangle.signal (cutoff k) s := by
      ext c
      simp [signal]
    simp only [mass,hz,payload,Prod.fst_zero,Prod.snd_zero,vecMul_zero,sub_zero,add_zero] at ht
    simpa only [Nat.cast_one,one_mul] using! select_bound
      (Pair.instanceDraw (blockSize k) (auxCount k) (narrow k))
      (fun (_ : Fin 1) x ↦ response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k)
        (slots k (Suffix.fits k).le) (0,Triangle.signal (cutoff k) x.1) t i z y x)
      (fun _ ↦ 0) B (fun _ ↦ ht)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [Real.sq_sqrt hp'] at hsq
  refine le_trans (ENNReal.ofReal_le_ofReal hsq) ?_
  simp only [B,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le,Pi.add_apply]
  exact ENNReal.ofReal_add_le

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.SingleCell
