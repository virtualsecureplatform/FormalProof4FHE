import FormalProof4FHE.LWE.GSWOneCircularNativeSparseTree

/-! # Interactive tests with a growing budget on the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
open Prediction NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeLevel (Fit flag column density density_nonneg Estimate estimate_two)

section

variable {n r a m : ℕ} {δ d : ℝ} {I : Type} [Fintype I]
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => (Fintype.card G : ℝ)

local notation "pt" => (Fin n → G) → Bits n → ℝ
local notation "M" => 2^r

variable {b g k c : ℕ}

theorem small_bound (hp : b+c*n+m*(2*g+k) ≤ a*n) :
    ((2:ℝ)^g)^m * (2^b * (((2:ℝ)^g)^(m-1) * (2^c/2^a)^n)) ≤ ((1/2:ℝ)^k)^m := by
  calc
    _ ≤ ((2:ℝ)^g)^m * (2^b * (((2:ℝ)^g)^m * (2^c/2^a)^n)) := by
      have hu : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
      gcongr
      omega
    _ = (2:ℝ)^(b+c*n+g*m+g*m) / 2^(a*n) := by
      rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,div_pow]
      ring
    _ ≤ _ := by
      rw [← pow_mul,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      convert hp using 1
      ring

theorem small (hp : b+n+m*(2*g+k) ≤ a*n) :
    ((2:ℝ)^g)^m * (2^b * (((2:ℝ)^g)^(m-1) * (2/2^a)^n)) ≤ ((1/2:ℝ)^k)^m :=
  by
    simpa using small_bound (n := n) (b := b) (m := m) (g := g) (k := k)
      (a := a) (c := 1) (by simpa using hp)

theorem tree_pass_bound (hr : 0 < r) (fit : Estimate M a δ (2^c)) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hp : b+c*n+M*(2*g+k) ≤ a*n)
    {P : pt} (h : Tree a b P) : NativeRows.Pass r k P := by
  intro f hf hb
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ K)) ?_
  apply le_of_pow_le_pow_left₀ fit.pos.ne' (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (adaptive_estimate hr fit hG f hf hb h)
    (by positivity : 0 ≤ K^M)).trans ?_
  rw [hg,Nat.cast_pow,Nat.cast_ofNat]
  exact small_bound hp

theorem tree_pass (hr : 0 < r) (fit : Fit M a δ) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hp : b+n+M*(2*g+k) ≤ a*n)
    {P : pt} (h : Tree a b P) : NativeRows.Pass r k P :=
  tree_pass_bound (a := a) (δ := δ) (c := 1) hr
    (by simpa using estimate_two fit) hG hg (by simpa using hp) h

def Random {X Y : Type} (a b : ℕ) (P : X → Y → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (F : I → X → Y → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Tree a b (F i)) ∧
    ∀ x y, P x y = ∑ i, p i * F i x y

theorem random_pass_bound (hr : 0 < r) (fit : Estimate M a δ (2^c)) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hp : b+c*n+M*(2*g+k) ≤ a*n)
    {P : pt} (h : Random a b P) : NativeRows.Pass r k P := by
  intro f hf hb
  obtain ⟨J,hJ,p,B,hp',hs,hl,he⟩ := h
  simp only [he,Finset.mul_sum,mul_left_comm (f _ _) (p _),Finset.expect_sum_comm,
    ← Finset.mul_expect,mul_left_comm K (p _)]
  calc
    _ ≤ ∑ i, p i * (1/2:ℝ)^k := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (tree_pass_bound hr fit hG hg hp (hl i) f hf hb) (hp' i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem random_pass (hr : 0 < r) (fit : Fit M a δ) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hp : b+n+M*(2*g+k) ≤ a*n)
    {P : pt} (h : Random a b P) : NativeRows.Pass r k P :=
  random_pass_bound (a := a) (δ := δ) (c := 1) hr
    (by simpa using estimate_two fit) hG hg (by simpa using hp) h

end

/-! ## Two-way communication on the original stored key -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open NativeHints (expose penalty penalty_small)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "GroupN" => Finset (Fin (dimension k))
open NativeCube (Enough)
open NativeRows (publicMask chosen change change_approx section_inputs Ready)
variable {a b r : ℕ} {δ : ℝ}

theorem Random.pull {X Y U V : Type} {P : X → Y → ℝ} (h : Random a b P)
    (f : U → X) (g : V → Y) : Random a b (fun x y ↦ P (f x) (g y)) := by
  obtain ⟨I,hI,p,F,hp,hs,hf,he⟩ := h
  exact ⟨I,hI,p,fun i x y ↦ F i (f x) (g y),hp,hs,
    fun i ↦ (hf i).pull f g,fun _ _ ↦ he _ _⟩

/-- Both parties know the public mask digits and exposed body data.
The first sees all masks and the second sees all bodies. The protocol
may be selected separately for each value of the shared data. -/
def Interactive (I : GroupN) (a b : ℕ) (D : offer) :=
  ∀ (A₀ : Mask) (c₀ : Body), ∃ F : Mask → (Body) → ℝ, Random a b F ∧
    ∀ A c, publicMask k I A = A₀ → expose k I c = c₀ →
      Pr[= true | D (save (A,c))].toReal = F A c

theorem ready {I : GroupN} {D : offer} (h : Interactive k I a b D)
    (hr : 0 < r) (fit : Fit (2^r) a δ) (hv : Enough k r)
    (hp : b+I.card+2^r*(2*NativeAux.bits k+k) ≤ a*I.card) :
    Ready k D (penalty k) := by
  obtain ⟨π,hπ⟩ := layout_subset k I rfl
  have he : chosen π = I := hπ
  rw [← he] at h
  refine ⟨r,_,hv,change_approx k D (chosen π),NativeRows.accurate k π ?_⟩
  intro X y hA hc
  obtain ⟨A,c,A₀,c₀,hm,hl,hx⟩ := section_inputs k π X y hA hc
  obtain ⟨F,hF,hs⟩ := h A₀ c₀
  simp only [NativeShift.table,hx,hs _ _ (hm _) (hl _)]
  exact random_pass hr fit (image_covers k _) (NativeAux.image_card k) hp (hF.pull A c)

theorem interactive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∃ (I : Finset (Fin (dimension i))) (a b r : ℕ) (δ : ℝ),
      Interactive i I a b (D i) ∧ 0 < r ∧ Fit (2^r) a δ ∧ Enough i r ∧
      b+I.card+2^r*(2*NativeAux.bits i+i) ≤ a*I.card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply NativeRows.ready_secure hl P D hd penalty penalty_small
  filter_upwards [h] with i hi
  obtain ⟨I,a,b,r,δ,hD,hr,fit,hv,hp⟩ := hi
  exact ready i hD hr fit hv hp

end

/-! ## A growing communication budget in either direction -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open NativeHints (expose penalty penalty_small)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k

open NativeCube (Enough)
open NativeRows (publicMask chosen change change_approx section_inputs Ready)
variable {a b r : ℕ} {δ : ℝ}

open NativeRows (block rows few_rows)

def price (i : ℕ) := order i / 2 - 2
def limit (i : ℕ) := (price i - 2) * rows i (order i)

theorem price_grows (c : ℕ) : ∀ᶠ i in atTop, c ≤ price i := by
  filter_upwards [NativeAdvice.order_grows (2*(c+2))] with i hi
  unfold price
  omega

theorem budget_grows (c : ℕ) :
    ∀ᶠ i in atTop, c * rows i (order i) ≤ limit i := by
  filter_upwards [price_grows (c+2)] with i hi
  exact Nat.mul_le_mul_right _ (show c ≤ price i-2 by omega)

local notation "q₀" => order k
local notation "p₀" => price k
local notation "m₀" => 2^(2*order k)

theorem room (ha : 2 ≤ p₀) : (8*p₀*2^p₀)^2 ≤ m₀ := by
  rw [mul_comm 2 q₀,pow_mul]
  apply Nat.pow_le_pow_left
  have he : 3+p₀+p₀ ≤ q₀ := by unfold price at *; omega
  calc
    _ ≤ 8*2^p₀*2^p₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.lt_two_pow_self (n := p₀)).le)
    _ = 2^(3+p₀+p₀) := by rw [pow_add,pow_add]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem fit_of_room (m : ℕ) (hm : 0 < m) (ht : 2*a ≤ m)
    (hu : (8*a*2^a)^2 ≤ m) : Fit m a ((a:ℝ)/(m:ℝ)) := by
  refine ⟨hm,by positivity,?_,div_mul_cancel₀ _ (by positivity),Or.inl hu⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast ht

theorem fit (ha : 2 ≤ p₀) : Fit m₀ p₀ ((p₀:ℝ)/((m₀:ℕ):ℝ)) := by
  have hm : 0 < (m₀:ℕ) := by positivity
  have ht : 2*p₀ ≤ m₀ := by
    have hv : 0 < 2^p₀ := by positivity
    have hh := Nat.mul_le_mul_left (8*p₀) (show 1 ≤ 2^p₀ from hv)
    have he : 8*p₀*2^p₀ ≤ (8*p₀*2^p₀)^2 := Nat.le_self_pow (by decide) _
    exact (show 2*p₀ ≤ 8*p₀*2^p₀ by omega).trans (he.trans (room k ha))
  exact fit_of_room _ hm ht (room k ha)

theorem block_card (hu : rows k q₀ ≤ N) : (block k q₀).card = rows k q₀ := by
  rw [block,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left hu]

theorem allowed (ha : 2 ≤ p₀) (hu : rows k q₀ ≤ N) :
    limit k + (block k q₀).card + m₀*(2*NativeAux.bits k+k) ≤ p₀*(block k q₀).card := by
  rw [block_card k hu]
  change (p₀-2)*rows k q₀ + rows k q₀ + rows k q₀ ≤ _
  rw [← Nat.succ_mul,← Nat.succ_mul,show (p₀-2).succ.succ = p₀ by omega]

/-- On every path, a mask bit costs one unit and a body bit costs
`price k` units. The budget is `(price k − 2) * rows k (order k)`. -/
theorem growing_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, Interactive i (block i (order i)) (price i) (limit i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply interactive_secure hl P D hd
  filter_upwards [h,price_grows 2,few_rows 1] with i hi ha hu
  rw [one_mul] at hu
  exact ⟨_,_,_,_,_,hi,Nat.mul_pos (by decide : 0 < 2) (NativeMoment.valid i).1,
    fit i ha,(NativeMoment.valid i).2.1,allowed i ha hu⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
