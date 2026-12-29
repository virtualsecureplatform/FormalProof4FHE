import FormalProof4FHE.LWE.GSWOneCircularSeedBudgetSecurity

/-! # Extra measurements with few possible effects on translated responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedMeasurements
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open OuterLWE (value Close)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalBits (loss band)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand)
open ParityGrid (Place encode free)

open LocalLevels (Agrees proxy)
open SeedBudget (Fits extra localIndex localDepth globalDepth)

/-! ## Translations visible to a stored observer -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "Y" => Affine.Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k

local notation "S" => StoredParity.Circuit.wires k
local notation "D₀" => aux k

local notation "adj" => IntervalDepth.observe k (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "E" => expand k e ι
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι

def Similar (F : offer) (u v : Y) :=
  ∀ (A : Mask) (b : Y), F (save (A,b+u)) = F (save (A,b+v))

theorem same (F : offer) (s : Ks) (v x y : Y) (h : Similar k F x y) :
    adj F s (v+x) = adj F s (v+y) := by
  rw [IntervalGrid.formula,IntervalGrid.formula]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [IntervalGrid.trial,IntervalGrid.trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext z
  rw [← add_assoc,← add_assoc,add_right_comm _ x z,add_right_comm _ y z,h A]

def Covered (F : offer) (b : ℕ) :=
  ∀ l : Ks, ∃ (tag : seed → Bits b) (v : Bits b → Y),
    ∀ x : seed, Similar k F (rel l (key l x)) (v (tag x))

theorem compare (F : offer) (l s : Ks) (v : Y)
    (hv : Similar k F (rel l s) v) :
    |adj F s (signal s) - adj F s 0| ≤ loss k (band k) +
      |adj F s (proxy k e ι l s + v) - adj F s 0| := by
  rw [LocalLevels.phases k e ι l s,← same k F s _ _ _ hv]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (IntervalBits.erase k T (band k) F s _) le_rfl)

theorem conditional (hk : 2 ≤ k) {b : ℕ} (hs : Fits k j a b)
    (F : offer) (hp : Covered k e ι F b) {P : Polynomial ℕ} (hf : Mixture S F (P.eval k))
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε)
    (l : Ks) :
    (𝔼 x, |adj F (key l x) (signal (key l x)) - adj F (key l x) 0|) ≤
      loss k (band k) + (price k ε + price k ε) := by
  obtain ⟨tag,v,hv⟩ := hp l
  have he := SeedBudget.local_energy k e ι l tag
    (by simp) hs
  let G (x : seed) := proxy k e ι l (key l x) + v (tag x)
  obtain ⟨A,u,hu⟩ := LocalLevels.affine k e ι hk l
  have hr := SeedBudget.compare k _ tag he hc F hf G
    ⟨fun _ ↦ A,fun z ↦ u + v z,fun x ↦ by
      unfold G
      rw [hu _ ⟨x,rfl⟩,add_assoc]⟩
  refine le_trans ?_ (add_le_add le_rfl hr)
  rw [← Finset.expect_const (ι := seed) Finset.univ_nonempty (loss k (band k)),
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ compare k e ι F l _ _ (hv x)

theorem finite (hk : 2 ≤ k) {b : ℕ} (hs : Fits k j a b)
    (F : offer) (hp : Covered k e ι F b) {P : Polynomial ℕ} (hf : Mixture S F (P.eval k))
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε) :
    adv F ≤ loss k (band k) + (price k ε + price k ε) := by
  rw [IntervalGrid.advantage_eq]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [ParityGrid.uniform k E]
  exact Finset.expect_le Finset.univ_nonempty fun l _ ↦ conditional k e ι hk hs F hp hf hc l

end

def Applicable (k : ℕ) (F : ViewObserver k) :=
  ∃ (j a b : ℕ) (e : Partition k j) (ι : Place j a), Fits k j a b ∧ Covered k e ι F b

theorem security (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (hc : ∀ᶠ i in atTop, Applicable i (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,h⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add IntervalBits.loss_small
    (negligible_ofReal_add hp hp))
  filter_upwards [hc,eventually_ge_atTop 2] with i hi hu
  obtain ⟨j,a,b,e,ι,hs,ht⟩ := hi
  exact ENNReal.ofReal_le_ofReal (finite i e ι hu hs _ ht (hf i) (h i))

/-! ## Allowing an extra observation with few effects on the changes -/

section

variable (k : ℕ)
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))

local notation "w" => width (FreeSet.index k)

local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "d" => free j (a+2)
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι
local notation "hcut" => cutoff k ≤ width k - band k

theorem share {H : Rows} {r : ℕ} {x y z : Y} (hx : Agrees k H r x z) (hy : Agrees k H r y z) :
    Agrees k H r x y := by
  refine ⟨fun c hc ↦ (hx.1 c hc).trans (hy.1 c hc).symm,?_⟩
  intro i u p h
  obtain ⟨h₁,h₂,h₃⟩ := hx.2 i u p h
  obtain ⟨h₄,h₅,h₆⟩ := hy.2 i u p h
  exact ⟨h₁.trans h₄.symm,h₂.trans h₅.symm,fun d' hd hl ↦
    (h₃ d' hd hl).trans (h₆ d' hd hl).symm⟩

def Measures {D : Type} (H : Rows) (r : ℕ) (F : offer) (L : Y → D) :=
  ∀ (A : Mask) (u v : Y), Agrees k H r u v → L u = L v → F (save (A,u)) = F (save (A,v))

theorem observation (hk : hcut) {F : offer} {D : Type} {L : Y → D}
    (hf : Measures k T a F L) {b : ℕ} {I' : Type} [Fintype I'] (hb : Fintype.card I' ≤ 2^b)
    (ht : ∀ l : Ks, ∃ tag : seed → I', ∀ x y : seed, tag x = tag y →
      ∀ w' : Y, L (w' + rel l (key l x)) = L (w' + rel l (key l y))) :
    Covered k e ι F b := by
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (α := I') (β := Bits b) (by simpa using hb)
  intro l
  obtain ⟨t,ht⟩ := ht l
  let index := fun x ↦ φ (t x)
  let rep := Function.invFun index
  refine ⟨index,fun u ↦ rel l (key l (rep u)),?_⟩
  intro x A y
  have he : t (rep (index x)) = t x := φ.injective (Function.invFun_eq (f := index) ⟨x,rfl⟩)
  apply hf A
  · exact share k (LocalLevels.agrees k e ι hk l _ y) (LocalLevels.agrees k e ι hk l _ y)
  exact ht _ _ he.symm _

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedMeasurements
