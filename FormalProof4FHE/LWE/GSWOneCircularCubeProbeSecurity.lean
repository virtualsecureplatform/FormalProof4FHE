import FormalProof4FHE.LWE.GSWOneCircularCubeProbeMoment

/-! # A labeled cube criterion for interval observations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CubeProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PairBalance (test)
open OuterLWE (value)
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open Extrapolate (score)

open NativeCube (PullsBack Dual Room)
open DyadicProbe (Root wave read)

/-! ## A dual norm bound after fixing the projected view -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1+1))
local notation "Ks" => Bits (dimension k)
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (FreeSet.aux k)
local notation "img" => BinaryAux.Image k (FreeSet.aux k)
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)

open OuterLWE (predicted)
open LabeledProjection (Simulates)

/-- A label of at most a bits can depend on the key. After fixing the
label and the raw observation, the answers have bounded dual norm. -/
def Low (D : free → offer) (r b a : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^a ∧
    ∃ (tag : free → I) (J : I → Obs → free → ℝ),
      (∀ i Y, Dual r (2^b) (J i Y)) ∧ ∀ s Y, test k (D s) Y = J (tag s) Y s

theorem low {D : free → offer} (hd : ∀ Y, Dual r (2^b) (fun s ↦ test k (D s) Y)) :
    Low D r b 0 := by
  exact ⟨Unit,inferInstance,by simp,fun _ ↦ (),fun _ Y s ↦ test k (D s) Y,fun _ ↦ hd,
    fun _ _ ↦ rfl⟩

variable {a l : ℕ} {ι : Bits n → Bits (dimension k)} {D : Bits n → ViewObserver k}
    (hι : PullsBack (Fin (2^(r+1+1))) ι) (hd : Low D r b a)
    (hi : (dimension k+1)^(FreeSet.aux k) ≤ 2^l)
    (hr : Room n (r+1) (r+1+1) b (a+l+t))

include hι hd hi hr in
theorem projected (h : Root (r+1) ω) (Z : (Rot) → Obs) :
    ‖𝔼 s, read k (r+1) ω (ι s) (fun T ↦ predicted k draw (D s) (ι s) (Z T))‖ ≤ δ := by
  let f := fun (s : free) (T : Rot) (Y : Ks → Obs) ↦ test k (D s) (Y (ι s) + Z T)
  refine (DiscGroups.weighted draw f (fun _ _ _ ↦ 0) (fun s T ↦ wave k (r+1) ω (ι s) T)
    (c := 0) (d := δ) ?_).trans_eq (by simp)
  intro Y hy
  obtain ⟨C,u,hu⟩ := OuterLWE.factors k µ _ _ Y hy
  obtain ⟨I,_,ha,tag,J,hj,he⟩ := hd
  have hp : Fintype.card (I × img) ≤ 2^(a+l) := by
    rw [Fintype.card_prod,BinaryAux.image_card,pow_add]
    exact Nat.mul_le_mul ha hi
  rw [zero_mul,zero_add]
  simp only [f,hu,he]
  exact labeled hι h hp (fun s ↦ (tag s,BinaryAux.code C (ι s)))
    (fun i T ↦ J i.1 (u i.2 + Z T)) (fun i _ ↦ hj i.1 _) hr

end

/-! ## The interval comparison for low dual norm -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (FreeSet.aux k)
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)

open OuterLWE (predicted)
open LabeledProjection (Simulates)

variable {a l : ℕ} {ι : Bits n → Bits (dimension k)} {D : Bits n → ViewObserver k}
    (hι : PullsBack (Fin (2^(r+1+1))) ι) (hd : Low D r b a)
    (hi : (dimension k+1)^(FreeSet.aux k) ≤ 2^l)
    (hr : Room n (r+1) (r+1+1) b (a+l+t))

include hι hd hi hr in
theorem compare {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ s, Simulates k (D s) ε) (z : Obs) :
    |𝔼 s, (value k µ (D s) (ι s) z - score fair (D s))| ≤
      2^(r+1) * FourProbe.cost k (ε + δ) := by
  refine DyadicProbe.compare k (r+1) ι D ?_ (add_nonneg he (by positivity)) z
  intro j ℓ y ω hw v
  let Z := fun x ↦ y + DyadicProbe.add k (r+1) j ℓ x v
  let view₀ := fun u ↦ read k (r+1) ω (ι u) (fun x ↦ value k µ (D u) (ι u) (Z x))
  let H := fun u ↦ read k (r+1) ω (ι u) (fun x ↦ predicted k draw (D u) (ι u) (Z x))
  have hh := projected hι hd hi hr hw Z
  have hb : ‖(𝔼 u, view₀ u) - 𝔼 u, H u‖ ≤ ε := by
    rw [← Finset.expect_sub_distrib]
    refine (PhasePacking.norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
    exact DyadicProbe.continuity k (r+1) ω hw _ _ _ fun x ↦ hc u _ _
  exact (norm_le_norm_sub_add (𝔼 u, view₀ u) (𝔼 u, H u)).trans (add_le_add hb hh)

end

/-! ## Choosing a sign from the free bits -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "Ks" => Bits (dimension k)
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

open OuterLWE (predicted)
open LabeledProjection (Simulates)

open ShiftBounds (below)
open NativeCube (dual_mono dual_constant)

noncomputable def gate (D : free → offer) (A : free → Bool) (s : free) :=
  if A s then D s else below k false

theorem gated {a : ℕ} {D : free → offer} (hd : Low D r b a) (A : free → Bool) :
    Low (gate D A) r b (a+1) := by
  obtain ⟨I,_,ha,tag,J,hj,he⟩ := hd
  refine ⟨I × Bool,inferInstance,?_,fun s ↦ (tag s,A s),
    fun i Y ↦ if i.2 then J i.1 Y else fun _ ↦ 0,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ ha
  · intro i Y
    dsimp only
    split
    · exact hj _ _
    exact dual_mono (dual_constant (by simp)) (one_le_pow₀ (by norm_num))
  intro s Y
  cases h : A s
  · simp [gate,h,PairBalance.test,below]
  simp [gate,h,he]

theorem blank (s : Ks) (z : Obs) :
    value k µ (below k false) s z - score fair (below k false) = 0 := by
  simp [OuterLWE.eval,PairBalance.test,score,below,PartialSearch.event,expectation_const]

theorem mix {D : free → offer} {c : ℕ} (hd : ∀ s, Mixture (wires k) (D s) c)
    (A : free → Bool) (s : free) : Mixture (wires k) (gate D A s) c := by
  unfold gate
  split
  · exact hd _
  exact ShiftBounds.constant k false c

end

/-! ## Mean absolute gap under the common projection -/

section

variable {k n r b t : ℕ} {ω : ℂ}
local notation "free" => Bits n
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "δ" => ((1/2:ℝ)^t + (1/2:ℝ)^t)

open OuterLWE (predicted)
open LabeledProjection (Simulates)

noncomputable def error (k r t : ℕ) (ε : ℝ) :=
  2 * (2^(r+1) * FourProbe.cost k (ε + ((1/2:ℝ)^t + (1/2:ℝ)^t)))

variable {a l : ℕ} {ι : Bits n → Bits (dimension k)} {D : Bits n → ViewObserver k}
    (hι : PullsBack (Fin (2^(r+1+1))) ι) (hd : Low D r b a)
    (hi : (dimension k+1)^(FreeSet.aux k) ≤ 2^l)
    (hr : Room n (r+1) (r+1+1) b (a+1+l+t))

theorem absolute_split {U : Type} (F : U → ℝ) (x y : U) (h : F y = 0) :
    |F x| = F (if decide (0 ≤ F x) then x else y) -
      F (if !(decide (0 ≤ F x)) then x else y) := by
  by_cases hh : 0 ≤ F x
  · simp [hh,h,abs_of_nonneg hh]
  simp [hh,h,abs_of_neg (lt_of_not_ge hh)]

include hι hd hi hr in
theorem absolute {c : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (hc : ∀ s, Mixture wire (D s) c) (z : Obs) :
    (𝔼 s, |value k µ (D s) (ι s) z - score fair (D s)|) ≤ error k r t ε := by
  let G := fun (s : free) (F : offer) ↦ value k µ F (ι s) z - score fair F
  let A := fun s ↦ decide (0 ≤ G s (D s))
  let B := fun s ↦ !(A s)
  have ht (s) : |G s (D s)| = G s (gate D A s) - G s (gate D B s) := by
    exact absolute_split (G s) (D s) (ShiftBounds.below k false) (blank (ι s) z)
  have hb (p : free → Bool) : |𝔼 s, G s (gate D p s)| ≤
      2^(r+1) * FourProbe.cost k (ε + δ) :=
    compare hι (gated hd p) hi hr he (fun s ↦ hu _ (mix hc p s)) z
  change (𝔼 s, |G s (D s)|) ≤ _
  simp_rw [ht]
  rw [Finset.expect_sub_distrib,error,two_mul]
  rw [sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (hb A)) ((neg_le_abs _).trans (hb B))

end

end FormalProof4FHE.LWE.GSWOneCircular.CubeProbe
