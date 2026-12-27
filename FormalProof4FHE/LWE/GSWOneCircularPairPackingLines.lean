import FormalProof4FHE.LWE.GSWOneCircularBlockMeanSecurity

/-! # Packing the key with blocks sharing at most one position -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairPacking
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

/-! ## Permuting the chosen set of bits in the block comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)

theorem realize {j : ℕ} (H : SetK) (hc : H.card = dimension j) :
    ∃ e : Partition k j, block k e = H := by
  let S : Set Pos := ↑H
  have hu : Fintype.card S = dimension j := by simp [S,hc]
  have hv : Fintype.card (↥Sᶜ) = N - dimension j := by
    rw [Fintype.card_compl_set,hu,Fintype.card_fin]
  let l : Fin (dimension j) ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hu])
  let r : Fin (N - dimension j) ≃ ↥Sᶜ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hv])
  let e : Partition k j := (Equiv.sumCongr l r).trans (Equiv.sumCompl (fun x ↦ x ∈ S))
  refine ⟨e,Finset.eq_of_subset_of_card_le ?_ (by rw [LocalInterval.block_card,hc])⟩
  intro i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  exact (l x).property

theorem common {a j : ℕ} {F : Y → ℝ} {ε : ℝ} (h : SmallMeans k a F ε j)
    (H : SetK) (hc : H.card = dimension j) (v : Y) :
    |BlockMean.average k H a F v| ≤ ε := by
  obtain ⟨e,rfl⟩ := realize k H hc
  exact h e v

end

/-! ## A family of small blocks covering no pair twice -/

section

variable {m q n : ℕ}
abbrev Name (q : ℕ) := Fin q × Fin q

local notation "plane" => Fin m × Fin (q*(m+1))

def point (p : Name q) (x : Fin m) : plane :=
  (x,⟨p.1.val + x.val*p.2.val, by
    calc
      _ < q + m*q := Nat.add_lt_add_of_lt_of_le p.1.isLt
        (Nat.mul_le_mul x.isLt.le p.2.isLt.le)
      _ = _ := by ring⟩)

theorem point_unique {p r : Name q} {x y : Fin m} (h : x ≠ y)
    (hx : point p x = point r x) (hy : point p y = point r y) : p = r := by
  have hx' : p.1.val + x.val*p.2.val = r.1.val + x.val*r.2.val :=
    congrArg (fun z ↦ z.2.val) hx
  have hy' : p.1.val + y.val*p.2.val = r.1.val + y.val*r.2.val :=
    congrArg (fun z ↦ z.2.val) hy
  have he : ((x.val:ℤ)-y.val) * ((p.2.val:ℤ)-r.2.val) = 0 := by
    zify at hx' hy'
    linarith
  have hn : (x.val:ℤ)-y.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
    (show x.val ≠ y.val from fun e ↦ h (Fin.ext e)))
  have hh : p.2.val = r.2.val := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  rw [hh] at hx'
  exact Prod.ext (Fin.ext (Nat.add_right_cancel hx')) (Fin.ext hh)

def inject (h : m*(q*(m+1)) ≤ n) : plane ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)

def points (h : m*(q*(m+1)) ≤ n) (p : Name q) : Fin m ↪ Fin n :=
  ⟨fun i ↦ inject h (point p i),fun _ _ he ↦ congrArg Prod.fst ((inject h).injective he)⟩

def line (h : m*(q*(m+1)) ≤ n) (p : Name q) := Finset.univ.map (points h p)

theorem line_size (h : m*(q*(m+1)) ≤ n) (p : Name q) : (line h p).card = m := by
  simp [line]

theorem cross (h : m*(q*(m+1)) ≤ n) {p r : Name q} {i u : Fin n} (hne : i ≠ u)
    (hi : i ∈ line h p) (hu : u ∈ line h p) (hi' : i ∈ line h r) (hu' : u ∈ line h r) :
    p = r := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨x',_,hx⟩ := Finset.mem_map.mp hi'
  obtain ⟨y',_,hy⟩ := Finset.mem_map.mp hu'
  have ex : point p x = point r x' := (inject h).injective hx.symm
  have ey : point p y = point r y' := (inject h).injective hy.symm
  have hx' : x = x' := congrArg Prod.fst ex
  have hy' : y = y' := congrArg Prod.fst ey
  subst x' y'
  exact point_unique (fun e ↦ hne (congrArg (points h p) e)) ex ey

end

/-! ## Counting the blocks meeting a prescribed set of pairs -/

section
variable {n : ℕ} {I : Type}

def Packing (H : I → Finset (Fin n)) (m : ℕ) :=
  (∀ i, (H i).card = m) ∧ ∀ i r, ∀ x y : Fin n, x ≠ y →
    x ∈ H i → y ∈ H i → x ∈ H r → y ∈ H r → i = r

theorem pack {m q : ℕ} (h : m*(q*(m+1)) ≤ n) : Packing (line h) m :=
  ⟨line_size h,fun _ _ _ _ hne ↦ cross h hne⟩

def Meets (H : Finset (Fin n)) (p : Fin n × Fin n) :=
  p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2

variable [Fintype I]

noncomputable def hit (H : I → Finset (Fin n)) (V : Finset (Fin n × Fin n)) :=
  Finset.univ.filter (fun i ↦ ∃ p ∈ V, Meets (H i) p)

theorem hits {m : ℕ} {H : I → Finset (Fin n)} (h : Packing H m)
    (V : Finset (Fin n × Fin n)) : (hit H V).card ≤ V.card := by
  let S := hit H V
  have he (i : ↥S) : ∃ p ∈ V, Meets (H i) p := (Finset.mem_filter.mp i.property).2
  choose p hp hm using he
  let f (i : ↥S) : ↥V := ⟨p i,hp i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh : p i = p j := congrArg Subtype.val hij
    obtain ⟨hx,hy,_⟩ := hm i
    rw [hh] at hx hy
    obtain ⟨hx',hy',hn⟩ := hm j
    exact Subtype.ext (h.2 i j _ _ hn hx hy hx' hy')
  simpa only [S,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem misses {H : I → Finset (Fin n)} {V : Finset (Fin n × Fin n)} {i : I}
    (h : i ∉ hit H V) (p : Fin n × Fin n) (hp : p ∈ V) : ¬Meets (H i) p :=
  fun he ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,he⟩)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairPacking
