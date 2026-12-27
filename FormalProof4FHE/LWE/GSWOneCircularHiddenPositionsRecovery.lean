import FormalProof4FHE.LWE.GSWOneCircularProjectionTestSecurity
import FormalProof4FHE.LWE.GSWOneCircularFreshSphereComparison

/-! # Fresh security with a hidden family of nearby keys -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

/-! ## A small signed overlap change under hidden flips -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "set" => Finset (Fin (dimension k))

def drift (U : set) (t c : Ks) := balance (restrict k U t) (restrict k U c)

theorem step (U : set) (t c : Ks) :
    (NativeShort.overlap (flip t U) c : ℤ) + drift k U t c =
      (NativeShort.overlap t c : ℤ) := by
  have he : record k U (flip t U) = record k U t := by
    funext i
    simp [record,FreshSphere.flip,Finset.mem_compl.mp i.property]
  rw [InsideKey.total k U,InsideKey.total k U t,he]
  unfold drift balance hits CountTails.total InsideKey.countOn
  push_cast
  have hv : (∑ i : ↥U, (((restrict k U (flip t U) i).toNat:ℤ) *
      ((restrict k U c i).toNat:ℤ))) +
      (∑ i : ↥U, (((restrict k U t i).toNat:ℤ) * ((restrict k U c i).toNat:ℤ))) =
      ∑ i : ↥U, ((restrict k U c i).toNat:ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hs : t i <;> simp [restrict,FreshSphere.flip,i.property,hs]
  linarith only [hv]

def Central {d : ℕ} (L : ℕ) (C : mat d) (t : Ks) (U : set) :=
  ∀ j, |drift k U t (C j)| < (L:ℤ)

noncomputable def charge {d : ℕ} (L : ℕ) (C : mat d) (t : Ks) (U : set) :=
  ∑ j, loss L (restrict k U t) (restrict k U (C j))

theorem paid {d : ℕ} (L : ℕ) (C : mat d) (t : Ks) (U : set) (h : ¬Central k L C t U) :
    1 ≤ charge k L C t U :=
  CountTails.bad (C := restrict k U ∘ C) h

theorem cost {d j : ℕ} (C : mat d) (U : set) (hu : U.card ≤ j) :
    (𝔼 t, charge k (radix k j) C t U) ≤ d * (2 * (1/2:ℝ)^exponent k) := by
  rw [InsideKey.uniform k U]
  refine Finset.expect_le Finset.univ_nonempty fun l _ ↦ ?_
  simp only [charge,InsideKey.restrict_eq]
  have hs : 2 * Fintype.card (↥U) * exponent k ≤ radix k j ^ 2 := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (CountTails.capacity k j)
  have ht := CountTails.union (NeZero.pos _) hs (restrict k U ∘ C)
  convert ht using 6
  rfl

end

/-! ## Recovering all count changes for a family of hidden subsets -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "set" => Finset (Fin (dimension k))

def index {d : ℕ} (L : ℕ) (C : mat d) (t : Ks) (U : set) : Fin d → ZMod (2*L) :=
  fun j ↦ ((BinaryAux.code C (flip t U) j).val : ZMod (2*L))

theorem identify {d L : ℕ} {C : mat d} {t : Ks} {U V : set}
    (hu : Central k L C t U) (hv : Central k L C t V)
    (he : index k L C t U = index k L C t V) :
    BinaryAux.code C (flip t U) = BinaryAux.code C (flip t V) := by
  funext j
  apply Fin.ext
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun he j)
  apply hh.eq_of_abs_lt
  simp only [BinaryAux.code,Nat.cast_mul,Nat.cast_ofNat]
  have ha := step k U t (C j)
  have hb := step k V t (C j)
  have hx := abs_lt.mp (hu j)
  have hy := abs_lt.mp (hv j)
  exact abs_lt.mpr (by omega)

noncomputable def recover {d : ℕ} (L : ℕ) (C : mat d) (t : Ks)
    (a : Fin d → ZMod (2*L)) : im d :=
  if h : ∃ U, Central k L C t U ∧ index k L C t U = a then
    BinaryAux.code C (flip t h.choose)
  else fun _ ↦ 0

theorem recovers {d L : ℕ} {C : mat d} {t : Ks} {U : set}
    (h : Central k L C t U) :
    BinaryAux.code C (flip t U) = recover k L C t (index k L C t U) := by
  have he : ∃ V, Central k L C t V ∧ index k L C t V = index k L C t U := ⟨U,h,rfl⟩
  rw [recover,dite_eq_left he]
  exact identify k h he.choose_spec.1 he.choose_spec.2.symm

def key {S : Type} (U : S → (set)) (p : Ks × S) := flip p.1 (U p.2)

theorem near {S : Type} [Fintype S] [Nonempty S] (d j : ℕ) (U : S → (set))
    (hu : ∀ x, (U x).card ≤ j) :
    Near k (key k U) d (Fin d → ZMod (2*radix k j)) (d * (2 * (1/2:ℝ)^exponent k)) := by
  intro C
  refine ⟨fun t x ↦ index k (radix k j) C t (U x),recover k (radix k j) C,?_⟩
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  refine le_trans ?_ (cost k C (U x) (hu x))
  refine Finset.expect_le_expect fun t _ ↦ ?_
  split
  · exact Finset.sum_nonneg fun i _ ↦ by unfold loss; split <;> norm_num
  next hh => exact paid k _ _ _ _ (fun hc ↦ hh (recovers k hc))

end

/-! ## A uniform security bound using the volume of possible flip sets -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fix" => observe k

local notation "set" => Finset (Fin (dimension k))

local notation "tiny" => (1/2:ℝ)^k

def Enough (d j volume side : ℕ) :=
  side * 2^((bits k j+1)*d + 2*k) ≤ volume

noncomputable def risk (k d : ℕ) := (d:ℝ) * (2 * (1/2:ℝ)^exponent k)

theorem power (d j : ℕ) :
    Fintype.card (Fin d → ZMod (2*radix k j)) = 2^((bits k j+1)*d) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_mul,pow_succ,mul_comm 2,radix]

theorem energy {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    {j d : ℕ} (U : S → (set)) (hu : ∀ x, (U x).card ≤ j) (hi : Function.Injective U)
    (a : Ks × S → J) (hs : Enough k d j (Fintype.card S) (Fintype.card J)) :
    Energy k (key k U) (label a) d (tiny + risk k d) := by
  refine pooled k _ ?_ a (near k d j U hu) ?_
  · intro t x y hh
    apply hi
    have he := congrArg (NativeShort.dif t) hh
    simpa only [key,flip_eq] using he
  rw [power,mul_assoc,← pow_add]
  exact hs

def All (d g : ℕ) (ε : ℝ) :=
  ∀ (S J : Type) [Fintype S] [Nonempty S] [Fintype J] (j : ℕ)
    (U : S → (set)) (a : Ks × S → J) (D : Ks × J → offer) (u v : Ks × J → Ks),
    (∀ x, (U x).card ≤ j) → Function.Injective U →
    Enough k d j (Fintype.card S) (Fintype.card J) → (∀ t, Mixture wire (D t) g) →
      (𝔼 t, 𝔼 x, |fix (D (t,a (t,x))) (flip t (U x)) (u (t,a (t,x))) -
        fix (D (t,a (t,x))) (flip t (U x)) (v (t,a (t,x)))|) ≤ ε

theorem lift {d g : ℕ} {ε : ℝ} (h : Private k d g (risk k d) ε) : All k d g ε := by
  intro S J _ _ _ j U a D u v hu hi hs hD
  have he := h _ _ _ _ D u v (energy k U hu hi a hs) hD
  rw [← Finset.univ_product_univ,Finset.expect_product] at he
  exact he

end

theorem risk_small (d : ℕ → ℕ) (hd : ∀ᶠ i in atTop, d i ≤ dimension i) :
    negligible (fun i ↦ ENNReal.ofReal (risk i (d i))) := by
  refine negligible_of_le ?_ (CountTails.fee_small d hd)
  intro i
  apply ENNReal.ofReal_le_ofReal
  change risk i (d i) ≤ 2 * risk i (d i)
  have hn : 0 ≤ risk i (d i) := by unfold risk; positivity
  linarith

theorem security (dims : ℕ → ℕ) (hd : ∀ j, dims j ≤ dimension j)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, All i (dims (atRoot i)) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := ProjectionTest.family dims hd hl P _
    (risk_small _ (LocalReserve.sizes dims hd))
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  exact lift i hi

end FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions
