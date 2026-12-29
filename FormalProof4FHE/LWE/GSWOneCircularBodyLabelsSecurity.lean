import FormalProof4FHE.LWE.GSWOneCircularBodyLabelsEnergy

/-! # The unmodified fresh GSW key with a response summary -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyLabels
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FreeSet (aux rounds)
open PrecisionBudget (span)

open LabeledProjection (Simulates)
open IntervalDepth (costAt total collect)
open NativeParity (offset)
open NativeSketch (centered)
open NativeTag (OnMasks Local)
open NativeFixedBody (test)
open NativeHints (record)

/-! ## A uniform estimate for the original unshifted game -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "Phase" => Bits (dimension k) → Affine.Body k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Affine.Body k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Gate" P:arg => Polynomial.eval k (NativeFixedBody.budget P)

theorem blank (F : offer) (C : Phase) (B : Flow) {b : Y} (h : Fits k F C B b) :
    Fits k F (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b := by
  obtain ⟨r,J,_,pick,U,t,_,_,hr,hu,he,_⟩ := h
  exact ⟨r,J,inferInstance,pick,U,t,fun _ ↦ 0,fun _ ↦ b,hr,hu,he,fun _ ↦ by simp [offset]⟩

theorem mean (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (F : offer) (hf : OnMasks k F (P.eval k)) (C : Phase) (B : Flow)
    (h : ∀ b, Fits k F C B b) :
    total k µ F C ≤ (N:ℝ)*fee ε := by
  refine (collect k µ F C B).trans ?_
  have hx (p : I) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, costAt k µ p F C B b s) ≤ fee ε :=
    Finset.expect_le Finset.univ_nonempty fun b _ ↦ per_body k P hc p F hf C B b (h b)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hx

def Covered (F : offer) := ∃ B : Flow, ∀ b, Fits k F Q B b

theorem finite (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (F : offer) (hf : OnMasks k F (P.eval k)) (h : Covered k F) :
    adv F ≤ (N:ℝ)*fee ε + (N:ℝ)*fee ε := by
  obtain ⟨B,hB⟩ := h
  exact (IntervalDepth.comparison k µ F).trans (add_le_add
    (mean k P hc F hf _ _ hB)
    (mean k P hc F hf _ _ (fun b ↦ blank k F Q B (hB b))))

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ F : ViewObserver i, OnMasks i F (P.eval i) → Covered i F →
        advantage (native i) (dimension i) (publicSamples i) (noise i) F ≤ δ i := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl (NativeFixedBody.budget P)
  have hn : negligible
      (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*IntervalFifteen.price i (ε i))) := by
    simpa only [size_eq] using scaled size (IntervalFifteen.price_small he)
  exact ⟨_,negligible_ofReal_add hn hn,fun i ↦ finite i P (hc i)⟩

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, Covered i (F i)) : DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hc⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hf,ht] with i hi hh
  exact ENNReal.ofReal_le_ofReal (hc i _ hi hh)

/-! ## The cost of an arbitrary response summary -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "L" => span k
local notation "r" => rounds k

/-- Number of positions reserved for projection when using all n bits. -/
def reserve := (5*L+7)*d + 2*w

theorem room {a h : ℕ} (hh : h ≤ N) (ha : a + reserve k ≤ h) :
    Space k h (2^a) := by
  unfold Space
  have hx := (Nat.succ_le_succ hh).trans (SeedBudget.sizeBound k)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx d))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,add_assoc]
  exact Nat.pow_le_pow_right (by decide) ha

theorem reserve_le (hr : 1 ≤ r) : reserve k ≤ 104*L^2*r^2 := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have hw := FreeSet.above k hr
  have h₁ : (5*L+7) * (2*r*w) ≤ 96*L^2*r^2 := by
    refine (Nat.mul_le_mul (show 5*L+7 ≤ 12*L by omega) (Nat.mul_le_mul_left _ hw)).trans ?_
    exact le_of_eq (by ring)
  have h₂ : 2*w ≤ 8*L^2*r^2 := by
    refine (Nat.mul_le_mul_left 2 hw).trans ?_
    rw [show 2*(4*(L*r)) = 8*(L*r) by ring,mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.le_self_pow (by decide) _))
  unfold reserve FreeSet.aux
  linarith only [h₁,h₂]

theorem loose {h a : ℕ} (U : Rows) (hh : 2*h ≤ U.card)
    (ha : a + reserve k ≤ h) (F : offer) (hf : NativeTag.Reads k U a F) :
    Covered k F := by
  have ht : U.card ≤ N := by simpa using (Finset.card_le_univ U)
  exact ⟨_,fun b ↦ local_fits k (room k (by omega : h ≤ N) ha) F Q _ b
    (NativeTag.block k U hh le_rfl F hf b)⟩

/-- A different encoding of response vectors is allowed at each base vector.
It need only identify the centered mask test on the translated responses. -/
def Reads (a : ℕ) (F : offer) :=
  ∀ b : Y, ∃ name : Ks → Bits a, ∀ s t, name s = name t →
    centered k F (b+Q s) = centered k F (b+Q t)

theorem reads {a : ℕ} (ha : a + reserve k ≤ N) (F : offer) (hf : Reads k a F) :
    Covered k F := by
  refine ⟨fun s ↦ Equiv.addRight (Q s),fun b ↦ ?_⟩
  obtain ⟨name,hn⟩ := hf b
  refine ⟨N,Bits a,inferInstance,name,fun _ ↦ Finset.univ,fun _ ↦ (fun _ ↦ false),
    fun _ ↦ 0,fun l ↦ b + Q (Function.invFun name l),?_,by simp,by simp,?_⟩
  · simpa only [Bits,Room,Space,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      using room k le_rfl ha
  intro s
  refine ⟨by simp [offset,add_comm],?_⟩
  exact hn _ _ (Function.apply_invFun_apply.symm)

theorem summary {a : ℕ} (ha : a + reserve k ≤ N) (F : offer)
    (f : Y → Bits a) (hf : ∀ x y, f x = f y → centered k F x = centered k F y) :
    Covered k F :=
  reads k ha F fun b ↦ ⟨fun s ↦ f (b+Q s),fun _ _ h ↦ hf _ _ h⟩

end

/-! ## Exposing all other responses and removing only the low internal terms -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "w" => width (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "fee" => IntervalFifteen.price k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Gate" P:arg => Polynomial.eval k (NativeFixedBody.budget P)

/-- The unmodified responses consist of this phase and a small term. -/
noncomputable def phase (T : Rows) (s : Ks) :=
  NativeHints.body k T s + IntervalBits.high k T w s

noncomputable def move (T : Rows) (s : Ks) :=
  Equiv.addRight (IntervalBits.high k T w s)

theorem erase (T : Rows) (F : offer) (s : Ks) :
    |IntervalDepth.observe k µ F s (Q s) - IntervalDepth.observe k µ F s (phase k T s)| ≤
      toll := by
  have h : Q s = phase k T s + IntervalBits.low k T w s := by
    rw [phase,IntervalBits.low,add_assoc,add_sub_cancel,NativePatch.patch_signal]
  rw [h]
  exact IntervalBits.erase k T w F s _

theorem compare (T : Rows) (F : offer) :
    (adv) F ≤ toll + total k µ F (phase k T) + total k µ F (fun _ ↦ 0) := by
  refine (IntervalDepth.comparison k µ F).trans (add_le_add ?_ le_rfl)
  unfold total
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty toll]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  · unfold IntervalDepth.difference
    exact (abs_sub_le _ (IntervalDepth.observe k µ F s (phase k T s)) _).trans
      (add_le_add (erase k T F s) le_rfl)
  exact le_add_of_nonneg_left (by unfold IntervalBits.loss Reduction.loss; positivity)

/-- For each fixed base and fixed exterior secret, the mask tests at
the different response shifts take at most l values. -/
def Few (T : Rows) (l : ℕ) (F : offer) :=
  ∀ b : Y, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ l ∧
    ∃ a : Ks → L, ∀ s t, record k T s = record k T t → a s = a t →
      centered k F (b + IntervalBits.high k T w s) = centered k F (b + IntervalBits.high k T w t)

theorem identified (T : Rows) {l : ℕ} (F : offer) (h : Few k T l F) (b : Y) :
    Local k T.card l F (phase k T) (move k T) b := by
  obtain ⟨L,hL,hl,a,ha⟩ := h b
  let f : Ks → NativeHints.Label k T × L := fun s ↦ (record k T s,a s)
  refine ⟨T,le_rfl,L,hL,hl,a,fun j _ ↦ CommonPhase.linear k T j,
    fun _ _ ↦ 0,fun j y ↦ b + IntervalBits.high k T w (Function.invFun f (j,y)),?_⟩
  intro s
  constructor
  · simp only [phase,move,Equiv.coe_addRight,CommonPhase.linear_body]
    abel
  have hh : f s = f (Function.invFun f (f s)) := Function.apply_invFun_apply.symm
  exact ha s _ (congrArg Prod.fst hh) (congrArg Prod.snd hh)

theorem finite_few (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (F : offer) (hf : OnMasks k F (P.eval k)) (T : Rows)
    {l : ℕ} (hs : Space k T.card l) (h : Few k T l F) :
    (adv) F ≤ toll + (N:ℝ)*fee ε + (N:ℝ)*fee ε := by
  have ha (b : Y) := local_fits k hs F _ _ b (identified k T F h b)
  exact (compare k T F).trans (add_le_add (add_le_add le_rfl (mean k P hc F hf _ _ ha))
    (mean k P hc F hf _ _ (fun b ↦ blank k F _ _ (ha b))))

end

/-! ## A subpolynomial reserve for the unmodified stored game -/

section
local notation "N" i:arg => dimension i
local notation "Y" i:arg => Affine.Body i
local notation "Rows" i:arg => Finset (Fin (dimension i))
local notation "wire" i:arg => StoredParity.Circuit.wires i
local notation "FTest" i:arg => ViewObserver i

theorem subpoly (c : ℕ) : ∀ᶠ i in atTop, (reserve i)^c ≤ i := by
  let P : Polynomial ℕ := (104 * Polynomial.X^2 * Polynomial.X^2)^c
  have h : Tendsto span atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) FreeSet.growing
    exact Nat.log_le_self _ _
  filter_upwards [h.eventually (eventually_polynomial_lt P),FreeSet.ready] with i hi hr
  have hh : (104 * span i^2 * span i^2)^c < 2^(span i) := by
    simpa only [P,Polynomial.eval_pow,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X] using hi
  refine Nat.le_of_lt_succ ((lt_of_le_of_lt (Nat.pow_le_pow_left
    ((reserve_le i hr.2.1).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.log_le_self _ (span i)) 2))) _) hh).trans_le ?_)
  exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)

theorem fits_eventually : ∀ᶠ i in atTop, reserve i ≤ (N i) := by
  filter_upwards [subpoly 1] with i hi
  rw [pow_one] at hi
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  exact hi.trans ((Nat.le_succ i).trans
    ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))))

theorem few (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, ∃ (T : Rows i) (l : ℕ), Space i T.card l ∧ Few i T l (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl (NativeFixedBody.budget P)
  have hn : negligible
      (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*IntervalFifteen.price i (ε i))) := by
    simpa only [size_eq] using scaled size (IntervalFifteen.price_small he)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add ActiveProducts.loss_small hn) hn)
  filter_upwards [hf,ht] with i hi h
  obtain ⟨T,l,hs,hT⟩ := h
  exact ENNReal.ofReal_le_ofReal (finite_few i P (hc i) (F i) hi T hs hT)

theorem disclosed (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (U : ∀ i, Rows i) (a : ℕ → ℕ) (ha : ∀ᶠ i in atTop, 2*(a i + reserve i) ≤ (U i).card)
    (leak : ∀ i, Y i → Bits (a i))
    (g : ∀ i, Y i → Bits (a i) → FTest i)
    (hg : ∀ᶠ i in atTop, ∀ b t, Mixture (wire i) (g i b t) (P.eval i)) :
    DigitSlice.Secure noise (fun i ↦ NativeTag.disclose i (U i) (leak i) (g i)) := by
  apply secure hl P
  · filter_upwards [hg] with i hi
    intro x
    let z := NativeTag.project i (U i) x
    refine ⟨_,z,hi z (leak i x),?_⟩
    funext A
    simp only [centered,NativeFixedBody.uniform,NativeTag.disclose_response,z]
  filter_upwards [ha] with i hi
  refine loose i (U i) hi le_rfl _ ⟨leak i,?_⟩
  intro x y hx hy A
  rw [NativeTag.disclose_response,NativeTag.disclose_response,hx,hy]

theorem almost_all (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, Reads i (dimension i - reserve i) (F i)) :
    DigitSlice.Secure noise F := by
  apply secure hl P F hf
  filter_upwards [ht,fits_eventually] with i hi he
  exact reads i (Nat.sub_add_cancel he).le _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.BodyLabels
