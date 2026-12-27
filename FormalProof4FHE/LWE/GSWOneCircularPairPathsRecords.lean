import FormalProof4FHE.LWE.GSWOneCircularPairViewSecurity

/-! # Records of adaptive reads and the uncharged response information -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairPaths
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

open BlockSweep (Approximates Expansion sweep)
open PairPacking (Name)

open PairPacking (Meets)

open BlockMean (average)

open SweepComparison (Rates)
open scoped Topology

open PairMass (Close)

open BlockMean (lift_add lift_zero)

/-! ## Only reports of nonzero outcomes need to be stable -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)

local notation "Rel" => Finset (Pos × Pos)
variable {a r : ℕ}

local notation "Cost" => SweepComparison.Budget k a r

abbrev Report (r : ℕ) := {V : Rel // V.card ≤ r}

def Stable (a : ℕ) (F : Y → ℝ) (R : Y → Report k r) : Prop :=
  ∀ b, F b ≠ 0 → ∀ H : SetK, (∀ p ∈ (R b).val, ¬Meets H p) → ∀ u : Coins k H,
    R (b + BlockMean.lift k H a u) = R b ∧ F (b + BlockMean.lift k H a u) = F b

noncomputable def part (F : Y → ℝ) (R : Y → Report k r) (V : Report k r) (b : Y) :=
  if R b = V then F b else 0

theorem unchanged {F : Y → ℝ} {R : Y → Report k r} (hs : Stable k a F R) (V : Report k r)
    (H : SetK) (hh : ∀ p ∈ V.val, ¬Meets H p) (b : Y) (u : Coins k H)
    (hb : part k F R V b ≠ 0) :
    part k F R V (b + BlockMean.lift k H a u) = part k F R V b := by
  have eq : R b = V := by
    by_contra he
    exact hb (ite_eq_right he)
  have hn : F b ≠ 0 := by simpa only [part,ite_eq_left eq] using hb
  subst V
  obtain ⟨hr,hf⟩ := hs b hn H hh u
  simp [part,hr,hf]

theorem supported {F : Y → ℝ} {R : Y → Report k r} (hs : Stable k a F R) (V : Report k r) :
    Supported k a V.val (part k F R V) := by
  intro H hh b u
  by_cases h : part k F R V b ≠ 0
  · exact unchanged k hs V H hh b u h
  by_cases h' : part k F R V (b + BlockMean.lift k H a u) ≠ 0
  · have he := unchanged k hs V H hh _ (-u) h'
    rw [add_assoc,← lift_add,add_neg_cancel,lift_zero,add_zero] at he
    exact he.symm
  exact (not_ne_iff.mp h').trans (not_ne_iff.mp h).symm

theorem budget {F : Y → ℝ} {R : Y → Report k r} (hs : Stable k a F R)
    (hu : ∀ b, |F b| ≤ 1) : Cost 1 F := by
  refine ⟨Report k r,inferInstance,Subtype.val,part k F R,
    fun V ↦ ⟨V.property,supported k hs V⟩,?_,?_⟩
  · intro b
    simpa [part,apply_ite abs] using hu b
  funext b
  simp [part,Finset.sum_apply]

end

/-! ## One common multiplier at all levels of each unordered pair -/

section

variable (k : ℕ)
local notation "RingK" => ZMod (modulus k)

local notation "Pos" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "z" => (2 : ZMod (modulus k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => (width k - IntervalBits.band k)

variable {a r : ℕ}

variable {H : Finset (Fin (dimension k))}

theorem entry (a : ℕ) (b : Coins k H) {i u : Pos} {d : Level}
    (h : Active k H i u d) :
    BlockMean.lift k H a b (atPair i u d) =
      z^(d.val+a+1) * b (ResponseBasis.sort k h) := by
  have hd : base ≤ d.val := h.2.2.2
  unfold BlockMean.lift
  erw [Finset.sum_apply,Finset.sum_eq_single (ResponseBasis.sort k h)]
  · erw [Pi.smul_apply,smul_eq_mul,ResponseBasis.entry k _ h,ite_eq_left (show
      (min i u,max i u) = (ResponseBasis.sort k h).val from rfl)]
    rw [mul_right_comm,← pow_add,show base+a+1+(d.val-base) = d.val+a+1 by omega]
  · intro p _ hp
    have hn : (min i u,max i u) ≠ p.val := fun he ↦ hp (Subtype.ext he.symm)
    erw [Pi.smul_apply,ResponseBasis.entry k p h,ite_eq_right hn,smul_zero]
  simp

theorem outside (a : ℕ) (b : Coins k H) (i u : Pos) (d : Level)
    (hn : ¬ Meets H (i,u)) : BlockMean.lift k H a b (atPair i u d) = 0 := by
  apply PairPacking.outside
  rintro ⟨i',u',d',ha,he⟩
  have he' := congrArg (address k) he
  erw [address_pair,address_pair] at he'
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he') |>.imp_right Prod.mk.inj
  exact hn ⟨ha.1,ha.2.1,ha.2.2.1⟩

theorem common (a : ℕ) (b : Coins k H) (i u : Pos) :
    ∃ w : RingK, ∀ d : Level, base ≤ d.val →
      BlockMean.lift k H a b (atPair i u d) = z^(d.val+a+1)*w ∧
      BlockMean.lift k H a b (atPair u i d) = z^(d.val+a+1)*w := by
  by_cases hn : Meets H (i,u)
  · obtain ⟨hi,hu,he⟩ := hn
    have h : Active k H i u (firstLevel k) := ⟨hi,hu,he,le_rfl⟩
    refine ⟨b (ResponseBasis.sort k h),fun d hd ↦ ⟨entry k a b ⟨hi,hu,he,hd⟩,?_⟩⟩
    have hr : Active k H u i d := ⟨hu,hi,he.symm,hd⟩
    rw [entry k a b hr,show ResponseBasis.sort k hr = ResponseBasis.sort k h by
      ext <;> simp [ResponseBasis.sort,min_comm,max_comm]]
  have hn' : ¬ Meets H (u,i) := fun h ↦ hn ⟨h.2.1,h.1,h.2.2.symm⟩
  exact ⟨0,fun d _ ↦ by rw [outside k a b i u d hn,outside k a b u i d hn',mul_zero]; exact ⟨rfl,rfl⟩⟩

end

/-! ## Every relative observation and all unaffected raw bits are free -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "z" => (2 : ZMod (modulus k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d

local notation "Rel" => Finset (Pos × Pos)
variable {a r : ℕ}

variable {H : Finset (Fin (dimension k))}
local notation "full" => (Finset.univ : Finset (Fin (dimension k)))

theorem free (a : ℕ) (b : Coins k H) (v : Y) :
    LocalLevels.Agrees k full a (v + BlockMean.lift k H a b) v := by
  constructor
  · intro c hc
    have hn : ¬ Internal k H c := by
      rintro ⟨i,u,d,ha,he⟩
      exact hc ⟨i,u,d,⟨Finset.mem_univ _,Finset.mem_univ _,ha.2.2⟩,he⟩
    rw [Pi.add_apply,PairPacking.outside k H a b c hn,add_zero]
  intro i u d hd
  obtain ⟨w,hw⟩ := common k a b i u
  obtain ⟨he,he'⟩ := hw d hd.2.2.2
  refine ⟨?_,?_,?_⟩
  · erw [Pi.add_apply,he,show z^(d.val+a+1)*w = -z^d.val * (2*(z^a*(-w))) by
      rw [pow_succ,pow_add]; ring]
    exact ParityGrid.low k d _ _
  · erw [Pi.add_apply,Pi.add_apply,he,he']
    abel
  intro d₀ h₀ hl
  have he₀ := (hw d₀ h₀.2.2.2).1
  erw [Pi.add_apply,Pi.add_apply,he,he₀,mul_add,← mul_assoc (z^(d.val-d₀.val))
      (z^(d₀.val+a+1)),← pow_add,show d.val-d₀.val+(d₀.val+a+1) = d.val+a+1 by omega]
  abel

def Same (V : Rel) (v w : Y) :=
  ∀ p ∈ V, ∀ d : Level, v (atPair p.1 p.2 d) = w (atPair p.1 p.2 d) ∧
    v (atPair p.2 p.1 d) = w (atPair p.2 p.1 d)

theorem same (a : ℕ) (b : Coins k H) (v : Y) {V : Rel} (hv : ∀ p ∈ V, ¬Meets H p) :
    Same k V (v + BlockMean.lift k H a b) v := by
  rintro ⟨i,u⟩ hp d
  have hl := hv (i,u) hp
  have hr : ¬ Meets H (u,i) := fun h ↦ hl ⟨h.2.1,h.1,h.2.2.symm⟩
  dsimp
  erw [Pi.add_apply,Pi.add_apply,outside k a b i u d hl,outside k a b u i d hr,
    add_zero,add_zero]
  exact ⟨rfl,rfl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairPaths
