import FormalProof4FHE.LWE.GSWOneCircularNativePrivateProjection

/-! # Interaction with a single private mask digit in each selected row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
open Prediction

section

open NativeRows (Pass)
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open BoundedMoment OracleComp
open scoped FormalProof4FHE ENNReal

variable {u r k g : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Part" => Fin u → G
local notation "K" => (Fintype.card G : ℝ)
local notation "P₀" => (Fin u → G) → Bits u → ℝ

theorem integrate {α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {F : α → (P₀)} (h : ∀ i, Pass r k (F i)) :
    Pass r k (fun U x ↦ ∑ i, p i * F i U x) := by
  intro f hv hb
  simp only [Finset.mul_sum,mul_left_comm (f _ _) (p _),Finset.expect_sum_comm,
    ← Finset.mul_expect,mul_left_comm K (p _)]
  calc
    _ ≤ ∑ i, p i * (1/2:ℝ)^k := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (h i f hv hb) (hp i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem average {α : Type} [Fintype α] [Nonempty α] {F : α → (P₀)}
    (h : ∀ i, Pass r k (F i)) : Pass r k (fun U x ↦ 𝔼 i, F i U x) := by
  have hh := integrate (fun _ : α ↦ (Fintype.card α:ℝ)⁻¹) (fun _ ↦ by positivity)
    (by simp [Fintype.card_ne_zero]) h
  simpa only [Fintype.expect_eq_sum_div_card,← Finset.mul_sum,div_eq_inv_mul] using hh

theorem sample {α : Type} [Fintype α] (μ : ProbComp α) {F : α → (P₀)}
    (h : ∀ i, Pass r k (F i)) :
    Pass r k (fun U x ↦ expectation μ (fun i ↦ F i U x)) := by
  apply integrate (fun i ↦ Pr[= i | μ].toReal) (fun _ ↦ ENNReal.toReal_nonneg) _ h
  simpa only [expectation,mul_one] using expectation_const μ 1

/-- Pay once for the short label of the original compressed batch.
The label may select a different response on every fiber. -/
theorem select {α : Type} [Fintype α] (hc : Fintype.card α = 2^g)
    (l : Bits u → α) {F : α → (P₀)} (h : ∀ i, Pass r (k+g) (F i)) :
    Pass r k (fun U x ↦ F (l x) U x) := by
  intro f hv hb
  let f' := fun (i : α) (x : Bits u) t ↦ if l x = i then f x t else 0
  have hv' (i x t) : |f' i x t| ≤ 1 := by
    by_cases hh : l x = i <;> simp [f',hh,hv]
  have hb' (i x) : Balanced r (f' i x) := by
    by_cases hh : l x = i
    · simpa only [f',ite_eq_left hh] using hb x
    intro t
    simp [f',hh]
  have he (U : Part) (x : Bits u) :
      f x (-binarySubsetSum U x) * F (l x) U x =
      ∑ i, f' i x (-binarySubsetSum U x) * F i U x := by
    simp [f',ite_mul]
  simp only [he,Finset.expect_sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : α, (1/2:ℝ)^(k+g) :=
      Finset.sum_le_sum fun i _ ↦ h i _ (hv' i) (hb' i)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        pow_add,mul_left_comm,← mul_pow]
      norm_num

end

/-! ## Interactive access to a single mask direction -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "Tmat" => Fin N → HelperEntropy.Image k

open LeftoverHash (binarySubsetSum)

local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "GroupN" => Finset (Fin (dimension k))
local notation "ScaleOK" => (atRoot k ≤ k)
open NativeBias (simulate)

open NativeRows (chosen change put insertRows Pass)
variable {u w a b r : ℕ}
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin (dimension k)
local notation "Part" => Fin u → HelperEntropy.Image k
local notation "g₀" => NativeAux.bits k

local notation "H₀" => HelperEntropy.Image k →+ (Fin (count k) → ZMod (modulus k))
open NativeBias (score_shifted)

local notation "ListC" => Finset (Fin (count k))
open NativeSparse (Random random_pass)
open NativeLevel (Fit)
open NativeMoment (image_covers)
variable {δ : ℝ}

/-- The masks on a single comparison differ in just one digit per
selected row, propagated to the gadget words sharing the reference t. -/
def related (hk : ScaleOK) (I : GroupN) (t : Fin M) (A B : Mask) :=
  ∃ T : Tmat, (∀ i ∉ I, T i = 0) ∧ B = A + rows k (digit k hk I t) T

/-- A different protocol is allowed for every reference, base mask and
value of the exposed bodies. -/
def Interactive (hk : ScaleOK) (I : GroupN) (a b : ℕ) (D : offer) :=
  ∀ (t : Fin M) (A₀ : Mask) (c₀ : Body), ∃ F : Mask → (Body) → ℝ, Random a b F ∧
    ∀ A c, related k hk I t A₀ A → expose k I c = c₀ →
      Pr[= true | D (save (A,c))].toReal = F A c

theorem rows_add (H : H₀) (T T' : Tmat) :
    rows k H (T + T') = rows k H T + rows k H T' := by
  ext i j
  simp [rows]

/-- A sufficient estimate on a pair of local variables. Here X is
fixed, including its original mask and body. -/
def Single (hk : ScaleOK) (π : π₀) (r : ℕ) (D : offer) :=
  ∀ (t : Fin M) (L : ListC) (X : Obs) (y : Bits w),
    Pass r (k+g₀) (fun (U : Part) x ↦
      Pr[= true | D (save (X + (move k (chosen π) L (put π y x) +
        (rows k (digit k hk (chosen π) t) (insertRows π U),0))))].toReal)

theorem interactive_single (hk : ScaleOK) (π : π₀) {D : offer}
    (h : Interactive k hk (chosen π) a b D)
    (hr : 0 < r) (fit : Fit (2^r) a δ) (hp : b+u+2^r*(2*g₀+(k+g₀)) ≤ a*u) :
    Single k hk π r D := by
  intro t L X y
  let I := chosen π
  let A₀ := X.1 + (change k I (put π y (fun _ ↦ false))).1
  let A := fun U : Part ↦ A₀ + rows k (digit k hk I t) (insertRows π U)
  let c := fun x ↦ X.2 + retain k I L (upperPart k I (put π y x))
  have he (U : Part) (x : Bits u) :
      X + (move k I L (put π y x) + (rows k (digit k hk I t) (insertRows π U),0)) =
      (A U,c x) := by
    refine Prod.ext ?_ ?_
    · simp only [A,A₀,move,Prod.fst_add,← add_assoc]
      rw [NativeRows.constant_mask k π y x (fun _ ↦ false)]
    simp only [move,Prod.snd_add,add_zero,c]
  have hm (U : Part) : related k hk I t A₀ (A U) :=
    ⟨insertRows π U,NativeRows.insert_outside π U,rfl⟩
  have hc (x : Bits u) : expose k I (c x) = expose k I X.2 := by
    unfold c
    rw [expose_add,hide,add_zero]
  obtain ⟨F,hF,hD⟩ := h t A₀ (expose k I X.2)
  change Pass r (k+g₀) (fun (U : Part) x ↦
    Pr[= true | D (save (X + (move k I L (put π y x) +
      (rows k (digit k hk I t) (insertRows π U),0))))].toReal)
  simp only [he,hD _ _ (hm _) (hc _)]
  exact random_pass hr fit (image_covers k _) (NativeAux.image_card k) hp (hF.pull A c)

set_option maxHeartbeats 500000 in
theorem single_good (hk : ScaleOK) (π : π₀) {D : offer} (h : Single k hk π r D) :
    Good k hk D (chosen π) r := by
  intro t L
  apply NativeRows.compare π _ (NativeCube.representative k r)
  intro T z y
  simp only [projected,score_shifted]
  refine average fun c ↦ sample _ fun x ↦ average fun T' ↦ average fun b ↦ sample _ fun e ↦ ?_
  let H := digit k hk (chosen π) t
  let X := fun j ↦ simulate k hk c x T' e (j + NativeBias.dither b) + (rows k H T,H z)
  let Y := fun U ↦ (rows k H (insertRows π U), (0 : Body))
  let Z := move k (chosen π) L
  have he (U : Part) (s : Ks) :
      simulate k hk c x T' e (binarySubsetSum T' s + NativeBias.dither b) +
        (Z s + (rows k H (T+insertRows π U),H z)) =
      X (binarySubsetSum T' s) + (Z s + Y U) := by
    rw [rows_add,show (rows k H T + rows k H (insertRows π U),H z) =
      (rows k H T,H z) + Y U by simp [Y]]
    unfold X
    abel
  change Pass r k (fun U l ↦
    Pr[= true | D (save (simulate k hk c x T' e
      (binarySubsetSum T' (put π y l) + NativeBias.dither b) +
      (Z (put π y l) + (rows k H (T+insertRows π U),H z))))].toReal)
  simp only [he]
  apply select (NativeAux.image_card k) (fun l ↦ binarySubsetSum T' (put π y l))
    (F := fun j U l ↦ Pr[= true | D (save (X j + (Z (put π y l) + Y U)))].toReal)
  intro j
  exact h t L (X j) y

/-! ## Shared data in the comparison for a single pair -/

local notation "idx" => atRoot k
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "pubRow" => publicColumn (native k) (n := N) (p := pub)
variable {A B : PlantedMasks.Mask k} {I : Finset (Fin (dimension k))}
  {t : Fin (count k)} {hk : atRoot k ≤ k}

/-- One residue modulo the helper modulus per selected row suffices
to describe the entire difference, even with both orders present. -/
theorem related.formula (h : related k hk I t A B) :
    ∃ b : Fin N → V, (∀ i ∉ I, b i = 0) ∧ ∀ i c,
      B i c = A i c + if source k I c = t then
        (scaleAt k I c:Q) * high (modulus_split k hk) (b i) else 0 := by
  obtain ⟨T,ht,rfl⟩ := h
  exact ⟨fun i ↦ T i (coordinate k),fun i hi ↦ congrFun (ht i hi) _,fun _ _ ↦ rfl⟩

theorem related.other (h : related k hk I t A B) (i : Fin N) (c : Fin M)
    (hc : source k I c ≠ t) : B i c = A i c := by
  obtain ⟨_,_,he⟩ := h.formula
  simp [he,hc]

theorem related.public (h : related k hk I t A B) (i : Fin N) (j : Fin pub) :
    B i (pubRow j) = A i (pubRow j) := by
  obtain ⟨_,_,he⟩ := h.formula
  simp [he,scaleAt,address_public]

theorem related.shared (h : related k hk I t A B) :
    NativeRows.publicMask k I B = NativeRows.publicMask k I A := by
  obtain ⟨b,hb,he⟩ := h.formula
  ext i c
  simp only [NativeRows.publicMask,Matrix.of_apply,he]
  by_cases hi : i ∈ I
  · have hz : (modulus idx : Q) * high (modulus_split k hk) (b i) = 0 := by
      simpa [high] using NativeRows.low_row k hk 0 (b i)
    simp only [ite_eq_left hi]
    by_cases ht : source k I c = t
    · rw [ite_eq_left ht,mul_add,mul_left_comm _ (scaleAt k I c:Q),hz,mul_zero,add_zero]
    simp [ht]
  simp [hi,hb i hi]

theorem of_interactive {D : offer} (h : NativeSparse.Interactive k I a b D) :
    Interactive k hk I a b D := by
  intro _ A₀ c₀
  obtain ⟨F,hF,he⟩ := h (NativeRows.publicMask k I A₀) c₀
  exact ⟨F,hF,fun _ _ ha hc ↦ he _ _ ha.shared hc⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
