import FormalProof4FHE.LWE.GSWOneCircularPhaseTangentFormula

/-! # Security of the test restricted to clean selections -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTangent
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open RowColumn (change)
open OuterLWE (value)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open NativeParity (offset)
open ExposedGroups (positions selected clear)

open ExposedGroups (StableAt difference)
open UniformCharge (eval)

/-! ## Returning to the unmodified interval sample -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))

variable {n : ℕ}
local notation "Rows" => Finset (Fin (dimension k))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "sel" e:arg u:arg => positions k (selected k e u)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k

theorem genuine {A : Rows} {B : bag} {F D : offer}
    (hg : ∀ X, PairBalance.test k D X = eval k F X * clear k A (B X)) :
    difference k B F A =
      𝔼 s, (value k µ D s (0,sig s) - score fair D) := by
  have hh : (fun X ↦ eval k F X * clear k A (B X)) = eval k D :=
    funext fun X ↦ (hg X).symm
  unfold ExposedGroups.difference
  rw [hh,UniformCharge.original,UniformCharge.independent,
    ← SecretFilter.plain,SecretFilter.translated_eq,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [offset,Prod.fst_zero,Prod.snd_zero,vecMul_zero,sub_zero,add_zero,stored]

theorem rekey {A : Rows} {B : bag} {F D : offer} (hs : ∀ r, StableAt k r B F)
    (hg : ∀ X, PairBalance.test k D X = eval k F X * clear k A (B X)) :
    |difference k B F A -
      𝔼 t, (value k µ D (FreshSphere.flip t A) (place k t) - score fair D)| ≤ 5*toll := by
  rw [genuine k hg]
  have he := Fintype.expect_equiv (FreeSet.move A)
    (fun s ↦ value k µ D s (place k (FreshSphere.flip s A)) - score fair D)
    (fun t ↦ value k µ D (FreshSphere.flip t A) (place k t) - score fair D)
    (fun s ↦ by
      change _ = value k µ D ((FreeSet.move A).symm (FreeSet.move A s)) _ - _
      rw [Equiv.symm_apply_apply]
      rfl)
  rw [← he,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [sub_sub_sub_cancel_right,abs_sub_comm]
  exact cancel k (keep k hs hg) s

noncomputable def price (n : ℕ) (a ε : ℝ) :=
  5*toll + FourProbe.cost k (ε + PhaseBudget.bill k n a)

theorem selected_bound {b' : ℕ} {ε a : ℝ} (hp : PhaseGroups.Bound k b' ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (e : Grid) {B : bag} {F : offer} {D : (All) → offer} (hs : ∀ r, StableAt k r B F)
    (hg : PhaseGroups.Keeps k e B F D) (hd : ∀ u, Mixture wire (D u) b') :
    |𝔼 u, difference k B F (sel e u)| ≤ price k n a ε := by
  let f := fun (u : All) (t : Ks) ↦ value k µ (D u) (liftKey t e u) (place k t) - score fair (D u)
  have h (t : Ks) : |𝔼 u, f u t| ≤ FourProbe.cost k (ε + PhaseBudget.bill k n a) :=
    hp hk hn e t B F D hg hd (place k t)
  have hl (p q : ℝ) : |p| ≤ |p-q| + |q| := by
    simpa only [sub_add_cancel] using abs_add_le (p-q) q
  refine (hl _ (𝔼 u, 𝔼 t, f u t)).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun u _ ↦ rekey k hs (hg u))
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ h t)

end

/-! ## Sampling a uniform set of n vertices -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

variable {n : ℕ}
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "sel" e:arg u:arg => positions k (selected k e u)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "wire" => StoredParity.Circuit.wires k
local notation "Perms" => Equiv.Perm (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

theorem enlarge {F : offer} {u v : ℕ} (hf : Mixture wire F u) (h : u ≤ v) :
    Mixture wire F v := by
  obtain ⟨L,hL,p,f,hp,ht,hs,he⟩ := hf
  exact ⟨L,hL,p,f,hp,ht,fun i ↦ (hs i).budget h,he⟩

variable {ε a : ℝ} {b u r : ℕ}

theorem layout (hp : PhaseGroups.Bound k b ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {B : bag} {D : Dets} {F : offer} (hb : ExposedGroups.Records k D B)
    (hd : ∀ i, Mixture wire (D i) u) (hf : Mixture wire F r)
    (hr : r + n*(u+2) + 1 ≤ b) (hs : ∀ j, StableAt k j B F) (e : Grid) :
    |𝔼 x, difference k B F (sel e x)| ≤ price k n a ε := by
  choose H hH he using fun x : All ↦ CleanTrials.quiet k hb hd (sel e x)
  refine selected_bound k hp hk hn e (D := fun x ↦ NativeOrbit.jointly F (H x)) hs ?_ ?_
  · intro x y
    have ht : PairBalance.test k (NativeOrbit.jointly F (H x)) y =
        eval k F y * eval k (H x) y := NativeOrbit.agree _ _ _
    rw [ht,he]
  intro x
  refine enlarge k (NativeOrbit.jointly_size hf (hH x)) ?_
  simpa only [positions,Finset.card_map,Finset.card_univ,Fintype.card_fin] using hr

theorem stable (hp : PhaseGroups.Bound k b ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {B : bag} {D : Dets} {F : offer} (hb : ExposedGroups.Records k D B)
    (hd : ∀ i, Mixture wire (D i) u) (hf : Mixture wire F r)
    (hr : r + n*(u+2) + 1 ≤ b) (hs : ∀ j, StableAt k j B F) :
    |𝔼 A ∈ SparseClique.supports N n, difference k B F A| ≤ price k n a ε := by
  obtain ⟨e⟩ := GroupGraph.grid k hn.1
  have he : (𝔼 A ∈ SparseClique.supports N n, difference k B F A) =
      𝔼 σ : Perms, 𝔼 x : All, difference k B F (sel (e.trans σ.toEmbedding) x) := by
    rw [Finset.expect_comm]
    symm
    refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
    intro x _
    rw [← UniformMarks.average (difference k B F) (sel e x)
      (by simp [positions] : (sel e x).card = n)]
    refine Finset.expect_congr rfl fun σ _ ↦ ?_
    rw [positions,positions,Finset.map_map]
    rfl
  rw [he]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun _ _ ↦ layout k hp hk hn hb hd hf hr hs _)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTangent
