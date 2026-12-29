import FormalProof4FHE.LWE.GSWOneCircularDiscTangentUniform

/-! # A signed comparison on the genuine GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscTangent
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval)
open ExposedGroups (StableAt Records)

open OuterLWE (value)
open ExposedGroups (positions selected)
open LabeledProjection (Simulates)
open scoped ComplexConjugate
open DiscChecks (Discount)
open PhaseTangent (place rekey enlarge)
open ExposedGroups (difference)

section
variable (k r : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Ks" => Bits (dimension k)
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "A" e:arg u:arg => positions k (selected k e u)
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "N" => dimension k
local notation "Perms" => Equiv.Perm (Fin (dimension k))
local notation "β" a:arg θ:arg => 2/a + DiscClip.slack (2^(r+1)) θ

variable {a θ ε : ℝ} {b c u : ℕ}

theorem selected_bound (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (hp : DyadicProbe.Separated r θ) (hc : Discount (β a θ) θ)
    {T : Where} (ht : T.card + m ≤ n)
    (e : Grid) {B : bag} {F : offer} {D : (All) → offer} (hs : ∀ j, StableAt k j B F)
    (hg : PhaseGroups.Keeps k e B F D)
    (he : 0 ≤ ε) (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    {P : Dets} (hr : Records k P B) (hd : ∀ i, Mixture wire (P i) b)
    (h₀ : n*(b+2) ≤ c) (hD : ∀ u, Mixture wire (D u) c) :
    |𝔼 u, difference k B F (A e u)| ≤ price k r (β a θ) θ ε B T e := by
  let f := fun (u : All) (t : Ks) ↦ value k µ (D u) (liftKey t e u) (place k t) - score fair (D u)
  have h (t : Ks) : |𝔼 u, f u t| ≤
      2^r * FourProbe.cost k (DiscGroups.price k (β a θ) θ ε e B T) :=
    DiscGroups.comparison k r hk hn hp hc ht e t hg he hu hr hd h₀ hD (place k t)
  have hl (p q : ℝ) : |p| ≤ |p-q| + |q| := by
    simpa only [sub_add_cancel] using abs_add_le (p-q) q
  refine (hl _ (𝔼 u, 𝔼 t, f u t)).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun u _ ↦ rekey k hs (hg u))
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ h t)

theorem layout (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (hs' : DyadicProbe.Separated r θ) (hc : Discount (β a θ) θ)
    {T : Where} (ht : T.card + m ≤ n)
    (he : 0 ≤ ε) (hp : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    {B : bag} {D : Dets} {F : offer} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b) (hf : Mixture wire F u)
    (hr : u + n*(b+2) + 1 ≤ c) (hs : ∀ j, StableAt k j B F) (e : Grid) :
    |𝔼 x, difference k B F (A e x)| ≤ price k r (β a θ) θ ε B T e := by
  choose H hH eqH using fun x : All ↦ CleanTrials.quiet k hb hd (A e x)
  refine selected_bound k r hk hn hs' hc ht e (D := fun x ↦ NativeOrbit.jointly F (H x)) hs
    ?_ he hp hb hd (by omega) ?_
  · intro x y
    have ht : PairBalance.test k (NativeOrbit.jointly F (H x)) y =
        eval k F y * eval k (H x) y := NativeOrbit.agree _ _ _
    rw [ht,eqH]
  intro x
  refine enlarge k (NativeOrbit.jointly_size hf (hH x)) ?_
  simpa only [positions,Finset.card_map,Finset.card_univ,Fintype.card_fin] using hr

def Supports (q v : ℝ) (n : ℕ) :=
  0 ≤ q ∧ q ≤ 1 ∧ PhaseBudget.Fits k n ∧
    ∃ (a θ : ℝ) (T : Finset (Fin n)), PhaseBudget.Ready k a ∧ DyadicProbe.Separated r θ ∧
      Discount (β a θ) θ ∧ T.card + m ≤ n ∧ ((β a θ) + θ*q)^T.card ≤ v

theorem stable {q v : ℝ} (h : Supports k r q v n)
    (he : 0 ≤ ε) (hp : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    {B : bag} {D : Dets} {F : offer} (hb : Records k D B) (hc' : Capped k q B)
    (hd : ∀ i, Mixture wire (D i) b) (hf : Mixture wire F u)
    (hr : u + n*(b+2) + 1 ≤ c) (hs : ∀ j, StableAt k j B F) :
    |𝔼 S ∈ SparseClique.supports N n, difference k B F S| ≤ bound k r ε v := by
  obtain ⟨hq,hu,hn,a,θ,T,hk,hs',hc,ht,hv⟩ := h
  obtain ⟨e⟩ := GroupGraph.grid k hn.1
  have hx : (𝔼 S ∈ SparseClique.supports N n, difference k B F S) =
      𝔼 σ : Perms, 𝔼 x : All, difference k B F (A (e.trans σ.toEmbedding) x) := by
    rw [Finset.expect_comm]
    symm
    refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
    intro x _
    rw [← UniformMarks.average (difference k B F) (A e x)
      (by simp [positions] : (A e x).card = n)]
    refine Finset.expect_congr rfl fun σ _ ↦ ?_
    rw [positions,positions,Finset.map_map]
    rfl
  rw [hx]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun _ _ ↦
    layout k r hk hn hs' hc ht he hp hb hd hf hr hs _).trans ?_)
  refine (price_average k r hq hu hc' hc e T ε).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (PhaseTrials.positive k))) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscTangent
