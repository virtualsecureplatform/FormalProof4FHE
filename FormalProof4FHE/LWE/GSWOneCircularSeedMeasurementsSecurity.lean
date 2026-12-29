import FormalProof4FHE.LWE.GSWOneCircularSeedMeasurementsAction

/-! # Arbitrary complete additive measurements with a bounded total cost -/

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

/-! ## Packing each extra linear measurement by the order of the residual shift -/

section

variable {p : ℕ} [NeZero p] (r : ℕ)

def digit (u : ZMod p) : Fin (2^r) :=
  ⟨2^r * u.val / p,(Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) (by positivity))⟩

theorem digit_value (u : ZMod p) (hu : (2^r:ℕ) • u = 0) :
    (digit r u).val * p = 2^r * u.val := by
  apply Nat.div_mul_cancel
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  simpa only [nsmul_eq_mul] using hu

theorem recover {u v : ZMod p} (hu : (2^r:ℕ) • u = 0) (hv : (2^r:ℕ) • v = 0)
    (he : digit r u = digit r v) : u = v := by
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^r)
  rw [← digit_value r _ hu,← digit_value r _ hv,he]

end

section

variable (k : ℕ)
local notation "W" => width k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k

local notation "R" => ZMod (modulus k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι
local notation "hcut" => cutoff k ≤ width k - band k

def remaining (a : ℕ) := band k - (a+1)

theorem annihilate (hk : hcut) (l s : Ks) :
    (2^remaining k a:ℕ) • rel l s = 0 := by
  funext c
  rw [Pi.smul_apply,Pi.zero_apply]
  by_cases hc : LocalLevels.Internal k T c
  · obtain ⟨i,u,p,hp,rfl⟩ := hc
    obtain ⟨v,hv⟩ := LocalLevels.factor k e ι hk l s hp
    have hm : W ≤ remaining k a + (p.val+a+1) := by
      have := hp.2.2.2
      unfold remaining
      omega
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hv,← mul_assoc,← pow_add,
      ← Nat.add_sub_of_le hm,pow_add]
    have hz : (2:R)^W = 0 := by
      rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,
        show 2^W = modulus k by unfold modulus; rfl,ZMod.natCast_self]
    rw [hz,zero_mul,zero_mul]
  rw [LocalLevels.outside k e ι l s hc,smul_zero]

theorem additive (hk : hcut) {F : offer} {n b : ℕ} {L : Y →+ (Fin n → R)}
    (hf : Measures k T a F L) (hb : remaining k a * n ≤ b) :
    Covered k e ι F b := by
  refine observation k e ι hk hf (I' := Fin n → Fin (2^remaining k a)) ?_ ?_
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hb
  intro l
  let X (x : seed) := rel l (key l x)
  refine ⟨fun x i ↦ digit (remaining k a) (L (X x) i),?_⟩
  intro x y ht v
  have hu (s : seed) (i : Fin n) : (2^remaining k a:ℕ) • L (X s) i = 0 := by
    have he := congrArg L (annihilate k e ι hk l (key l s))
    rw [map_nsmul,map_zero] at he
    exact congrFun he i
  rw [map_add,map_add]
  exact congrArg (L v + ·) (funext fun i ↦ recover _ (hu x i) (hu y i) (congrFun ht i))
end

/-! ## Security with extra complete additive measurements -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))

local notation "R" => ZMod (modulus k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "hcut" => cutoff k ≤ width k - band k

def Observes (H : Rows) (r n : ℕ) (F : offer) :=
  ∃ L : Y →+ (Fin n → R), Measures k H r F L

theorem apply_extra {F : offer} {n b : ℕ} (hk : hcut)
    (hf : Observes k T a n F) (hs : Fits k j a b) (hb : remaining k a * n ≤ b) :
    Applicable k F := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨j,a,b,e,ParityGrid.place j a,hs,additive k e _ hk hL hb⟩

def words := 64 * (FreeSet.rounds k)^2

theorem room (hk : 8 ≤ k) (r : ℕ) : remaining k r * words k ≤ extra k := by
  have hl : 3 ≤ span k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hd : band k ≤ (span k+1)^2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ k))) _
  have hu : remaining k r ≤ 2*(span k)^2 :=
    (Nat.sub_le _ _).trans (hd.trans (by nlinarith))
  refine (Nat.mul_le_mul_right (words k) hu).trans ?_
  unfold words SeedBudget.extra
  exact le_of_eq (by ring)

end

local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem general (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ (j a n b : ℕ) (e : Partition i j), Fits i j a b ∧
      remaining i a * n ≤ b ∧ Observes i (block i e) a n (F i)) :
    DigitSlice.Secure noise F := by
  refine security hl P F hf ?_
  filter_upwards [h,LocalLevels.active_bound] with i hi hk
  obtain ⟨j,a,n,b,e,hs,hb,ht⟩ := hi
  exact apply_extra i e hk ht hs hb

theorem local_block (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ e : Partition i (localIndex i),
      Observes i (block i e) (localDepth i) (words i) (F i)) : DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.local_fits,eventually_ge_atTop 8] with i hi hs hk
  obtain ⟨e,he⟩ := hi
  exact ⟨_,_,_,_,e,hs,room i hk _,he⟩

theorem whole (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Observes i Finset.univ (globalDepth i) (words i) (F i)) :
    DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.full_fits,eventually_ge_atTop 8] with i hi hs hk
  obtain ⟨e⟩ := LocalLevels.exists_block (i := i) le_rfl
  have he : block i e = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [LocalInterval.block_card])
  exact ⟨_,_,_,_,e,hs,room i hk _,by rwa [he]⟩

end FormalProof4FHE.LWE.GSWOneCircular.SeedMeasurements
