import FormalProof4FHE.LWE.GSWOneCircularUniformChargeDepth

/-! # Uniform certificate cost for the actual self-key comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open FreeSet (amount)
open ReverseCube (Supported weights excess)

/-! ## The fixed-parameter comparison for the unaltered stored key -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "m" => amount k
local notation "sets" => PositiveSet.sets k
local notation "L" => span k

variable {J : Type} [Fintype J] [Nonempty J] {b D : ℕ}

/-- Every direction has b slots. Each slot can select one of the
weight tests on the complete input. -/
noncomputable def weight (tag : ↥sets → Fin b → J) (V' : J → offer) :=
  weights tag (fun j ↦ eval k (V' j))

def Valid (tag : ↥sets → Fin b → J) (V' : J → offer) (F : offer) :=
  Supported (shift k) (weight k tag V') (eval k F)

noncomputable def cost (tag : ↥sets → Fin b → J) (V' : J → offer) (q : ℝ) :=
  excess (weight k tag V') q

theorem finite (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : SparseSigns.Bound k ((budget P).eval k) δ)
    (hd : D ≤ K) (he : 1 ≤ D) (hb : 1 ≤ b) (hj : Fintype.card J ≤ K^m)
    (tag : ↥sets → Fin b → J) (V' : J → offer)
    (hv : ∀ j, Mixture wire (V' j) (P.eval k)) (F : offer) (hf : Mixture wire F (P.eval k))
    (h : Valid k tag V' F) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |score realView F - score fair F| ≤ price b D q (cost k tag V' q) δ := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  rw [← original,← independent]
  exact ReverseCube.comparison (shift k) (raw k) tag (extend k P V' hv)
    (indexed k hd P hk hs hj hu) (start k P hf) h hb he hq hq' hδ

theorem compare (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : SparseSigns.Bound k ((budget P).eval k) δ)
    (hd : D ≤ K) (he : 1 ≤ D) (hb : 1 ≤ b) (hj : Fintype.card J ≤ K^m)
    (tag : ↥sets → Fin b → J) (V' : J → offer)
    (hv : ∀ j, Mixture wire (V' j) (P.eval k)) (F : offer) (hf : Mixture wire F (P.eval k))
    (h : Valid k tag V' F) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (adv) F ≤ price b D q (cost k tag V' q) δ + IntervalTriangle.baseline k F := by
  change |score realView F - score (GSWOneCircular.zero g N pub µ) F| ≤ _
  exact (abs_sub_le _ (score fair F) _).trans
    (add_le_add (finite k hk hs P hδ hu hd he hb hj tag V' hv F hf h hq hq')
      (abs_sub_comm _ _).le)

end

/-! ## Certificates checked under the uniform distribution -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "m" => amount k
local notation "sets" => PositiveSet.sets k
local notation "L" => span k

/-- Only the mean excess on a uniform input is charged. The certificate
is evaluated on the full stored input and is independent of the secret. -/
def Certified (P : Polynomial ℕ) (c : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (b : ℕ) (tag : ↥sets → Fin b → J)
    (V' : J → offer), 1 ≤ b ∧ b ≤ L^c ∧ Fintype.card J ≤ K^m ∧
      (∀ j, Mixture wire (V' j) (P.eval k)) ∧ Valid k tag V' F ∧
      cost k tag V' (allowance k) ≤ ρ

theorem monotone {δ : ℝ} {a : ℕ} (h : SparseSigns.Bound k a δ) :
    SparseSigns.Bound k a (max δ 0) := by
  intro T _ J _ r hr signs tag z D hf
  exact (h hr signs tag z D hf).trans (le_max_left _ _)

theorem priced (P : Polynomial ℕ) (F : offer) (hf : Mixture wire F (P.eval k))
    {c : ℕ} {ρ : ℝ} (hc : Certified k P c ρ F) (hk : FreeSet.Ready k) (hs : 4*m ≤ L)
    {δ : ℝ} (hu : SparseSigns.Bound k ((budget P).eval k) δ)
    {a : ℕ} (hr : 4*(a+1)+2 ≤ rounds k) :
    (adv) F ≤ 1/(k+1:ℝ)^(a+1) +
      (overhead a c k (max ρ 0) (max δ 0) + IntervalTriangle.baseline k F) := by
  obtain ⟨J,_,_,b,tag,V',hb,hh,hj,hv,he,hp⟩ := hc
  have hL : L ≤ K := Nat.log_le_self _ _
  have hD := length k hr
  have hq : allowance k ≤ 1 := by
    have hx : 1 ≤ (L:ℝ) := by
      have ht : rounds k ≤ L := Nat.log_le_self _ _
      exact_mod_cast (by omega : 1 ≤ L)
    exact div_le_one_of_le₀ (one_le_pow₀ hx) (by positivity)
  have hh' := compare k hk hs P (le_max_right _ _) (monotone k hu)
    (by omega : steps a k ≤ K) hD.1 hb hj tag V' hv F hf he
    (show 0 ≤ allowance k by unfold allowance; positivity) hq
  rw [← add_assoc]
  refine hh'.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (price_le k hr hh (le_max_right ρ 0) (le_max_right δ 0))
  unfold price
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (hp.trans (le_max_left _ _)) le_rfl) (by positivity)))

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) (c : ℕ)
    (hc : ∀ᶠ i in atTop, Certified i P c (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := SparseSigns.uniform hl (budget P)
  have hn (a : ℕ) := negligible_ofReal_add
    (overhead_small a c (ρ := fun i ↦ max (ρ i) 0) (δ := fun i ↦ max (δ i) 0)
      (by simpa using hr) (by simpa using hd)) (IntervalTriangle.zero_private hl P F hf)
  refine criterion (fun _ ↦ abs_nonneg _) _ ?_ hn ?_
  · intro a i
    unfold overhead IntervalTriangle.baseline
    positivity
  intro a
  filter_upwards [hc,FreeSet.ready,FreeSet.sparsity 4,
    FreeSet.growing.eventually (eventually_ge_atTop (4*(a+1)+2))] with i hh hi hs hx
  exact priced i P (F i) (hf i) hh hi hs (hu i) hx

end FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
