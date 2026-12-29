import FormalProof4FHE.LWE.GSWOneCircularTableSeedSecurity
import FormalProof4FHE.LWE.GSWOneCircularChoiceTableLayout
import FormalProof4FHE.LWE.GSWOneCircularOriented

/-! # A change of upper mask entries with all responses fixed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskLift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Putting each product into one mask column while retaining all responses -/

section

variable {p v d h : ℕ} [NeZero p]
variable (a : ℕ) (s : Bits d)
local notation "I" => Triangle.Index d
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "bits" => binaryEmbed (R := ZMod p) s
local notation "H" => (2 : ZMod p)^a

/-- Unit coefficients for the changes of mask. -/
def Fits (U : Mask) :=
  ∀ c : I, (∑ i, bits i * U c i) = bits (Half.pair c).1 * bits (Half.pair c).2

def add (A U : Mask) : Mask := A + H • U

omit [NeZero p] in
theorem extend (A U : Mask) (hu : Fits s U) :
    bits ᵥ* rows (add a A U) + Triangle.signal a s = bits ᵥ* rows A := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  have he := hu (Triangle.rank i j h)
  rw [Half.pair_rank] at he
  have hx (Y : Mask) (u : Fin d) (c : I) : rows Y u c = Y c u := rfl
  simp only [vecMul,dotProduct,hx,add,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Triangle.signal_rank]
  simp_rw [mul_left_comm _ ((2:P)^a),← Finset.mul_sum,he]
  ring

omit [NeZero p] in
theorem common (A U : Mask) (hu : Fits s U) (f : Body) :
    TableSeed.entry a (add a A U) s f true =
      (rows (add a A U),(TableSeed.entry a A s f false).2) := by
  refine Prod.ext rfl ?_
  simp only [TableSeed.entry,encode,Recycle.batch,ite_true,Bool.false_eq_true,
    ite_false,add_zero]
  rw [add_comm f,← add_assoc,extend a s A U hu]

theorem low (hp : p = v*h) (hv : v ∣ 2^a) (A U : Mask) :
    TableSeed.digits v (add a A U) = TableSeed.digits v A := by
  have hz : NativeTriangle.low hp ((2:P)^a) = 0 := by
    rw [← show ((2^a : ℕ) : P) = 2^a by simp,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hv
  funext c i
  simp only [TableSeed.digits,add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ← NativeTriangle.low_apply hp,map_add,map_mul,hz,zero_mul,add_zero]

/-- One coefficient per pair, linear in the binary secret. -/
def linear (o : Oriented.Plan d) : Mask := fun c i ↦
  if i = Oriented.other o c then bits (Oriented.owner o c) else 0

omit [NeZero p] in
theorem linear_fits (o : Oriented.Plan d) : Fits s (linear (p := p) s o) := by
  intro c
  simp only [linear,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases ho : o c <;> simp [Oriented.owner,Oriented.other,ho,mul_comm]

/-- Only pairs with two set bits trigger an increment. -/
def sparse : Mask := linear s (fun c ↦ s (Half.pair c).2)

omit [NeZero p] in
theorem sparse_fits : Fits s (sparse (p := p) s) := linear_fits _ _

omit [NeZero p] in
theorem sparse_rank (A : Mask) (i j : Fin d) (hi : i < j) (u : Fin d) :
    add a A (sparse s) (Triangle.rank i j hi) u =
      A (Triangle.rank i j hi) u + if s i ∧ s j ∧ u = j then H else 0 := by
  cases h : s j <;> cases h' : s i <;>
    simp [add,sparse,linear,Oriented.other,Oriented.owner,Half.pair_rank,h,h',
      binaryEmbed,mul_ite]

end

/-! ## How the common-response difference depends on one seed -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "raw" => NativeTriangle.Table m k → ProbComp Bool

local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "reader" => BareTriangle.observer m k

local notation "pen" D:arg s:arg =>
  SparseBlank.error k (BareTriangle.test m k D) (Core.pad (NativeTriangle.split m k) s)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

noncomputable def target (D : offer) :=
  BareTriangle.realMean k D - score ideal D

def changed (A U : Mask) (s : Keys) (f : Body) : Tr :=
  (rows (add b A U),(table m k A s f false).2)

/-- Both calls receive exactly the same ordinary response vector. -/
noncomputable def change (F : raw) (A U : Mask) (s : Keys) (f : Body) :=
  Pr[= true | F (changed m k A U s f)].toReal -
    Pr[= true | F (table m k A s f false)].toReal

theorem same_price (hk : ok) (A U : Mask) :
    charge m k (add b A U) = charge m k A := by
  simp only [TableSeed.charge,TableSeed.realCost,
    low b (split_low k hk) (pow_dvd_pow 2 (bits_fit k hk).1)]

theorem point (hk : ok) (he : B ≤ 2^idx) (D : offer)
    (A U : Mask) (s : Keys) (hu : Fits s U) (f : Body) (hf : Bounded m k f) :
    |change m k (reader D) A U s f - target k D| ≤
      (charge m k A + charge m k A) + (rho + pen D s) := by
  have ht := TableSeed.genuine m k hk he D (add b A U) s f hf
  rw [same_price m k hk,TableSeed.table,common b s A U hu] at ht
  rw [change,target,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add ht
    (TableSeed.ordinary m k hk he D A s f hf)).trans (le_of_eq (by ring)))

theorem endpoints (D : offer) : abs (adv D - |target k D|) ≤ TableSeed.error k D := by
  have hx : score (GSWOneCircular.real g (dimension k) pub (fresh k)) D =
      BareTriangle.realMean k D := by
    rw [← NativeMeasure.real_law]
    exact Finset.expect_congr rfl fun s _ ↦ (FirstSecret.genuine_law k D s).symm
  change abs (abs (score (GSWOneCircular.real g (dimension k) pub (fresh k)) D -
    score (zero g (dimension k) pub (fresh k)) D) - |target k D|) ≤ _
  rw [hx,target]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact le_rfl

end

/-! ## Arbitrary choices of secret-dependent seeds and placements -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "eta" => NativeTriangle.cost m k
local notation "raw" => NativeTriangle.Table m k → ProbComp Bool

local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "reader" => BareTriangle.observer m k

local notation "pen" D:arg s:arg =>
  SparseBlank.error k (BareTriangle.test m k D) (Core.pad (NativeTriangle.split m k) s)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

variable {S R : Type} [Fintype S] [Fintype R] (X : S → Bits (m.len k))
variable (A U : S → R → Masks m k) (f : S → R → Errors m k)

noncomputable def bill := 𝔼 x, 𝔼 r, charge m k (A x r)

noncomputable def average (F : raw) :=
  𝔼 x, 𝔼 r, change m k F (A x r) (U x r) (X x) (f x r)

noncomputable def deviation (D : offer) :=
  𝔼 x, 𝔼 r, |change m k (reader D) (A x r) (U x r) (X x) (f x r) - target k D|

theorem finite [Nonempty R] (hk : ok) (he : B ≤ 2^idx) (D : offer)
    (hu : ∀ x r, Fits (X x) (U x r)) (hf : ∀ x r, Bounded m k (f x r)) [Nonempty S] :
    deviation m k X A U f D ≤
      (bill m k A + bill m k A) + (rho + 𝔼 x, pen D (X x)) := by
  have hs := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦
      point m k hk he D (A x r) (U x r) (X x) (hu x r) (f x r) (hf x r)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hs
  exact hs

theorem compare [Nonempty R] [Nonempty S] (D : offer) :
    abs (adv D - |average m k X A U f (reader D)|) ≤
      TableSeed.error k D + deviation m k X A U f D := by
  refine (abs_sub_le _ _ _).trans (add_le_add (endpoints k D) ?_)
  rw [abs_sub_comm]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have ht := Finset.abs_expect_le Finset.univ (fun x ↦ 𝔼 r,
    (change m k (reader D) (A x r) (U x r) (X x) (f x r) - target k D))
  have hz := ht.trans (Finset.expect_le_expect fun x _ ↦
    Finset.abs_expect_le Finset.univ (fun r ↦
      change m k (reader D) (A x r) (U x r) (X x) (f x r) - target k D))
  simp only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hz
  exact hz

theorem uniform_charge (hk : ok) :
    (𝔼 A, charge m k A) ≤ eta := by
  have hn : 0 ≤ 𝔼 X, TableSeed.total m k X :=
    Finset.expect_nonneg fun _ _ ↦ TableSeed.nonneg _
  exact (le_add_of_nonneg_right hn).trans (TableSeed.costs m k hk)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskLift
