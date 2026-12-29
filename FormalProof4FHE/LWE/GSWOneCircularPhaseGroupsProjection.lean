import FormalProof4FHE.LWE.GSWOneCircularPhaseGroupsChoice

/-! # The signed grouped comparison under ordinary binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open OuterLWE (value predicted)
open scoped ComplexConjugate
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open ExposedGroups (positions selected clear)

/-! ## The projection labels for one fixed set of drawing coins -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Rot" => Fin (dimension k) → Fin 4
local notation "Batch" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "g" => native k

variable {n : ℕ}
local notation "Rows" => Finset (Fin (dimension k))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "A" e:arg u:arg => positions k (selected k e u)
local notation "d" => FreeSet.aux k
local notation "Labels" => Fin (FreeSet.aux k) → Fin (2*n+1)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))

def Keeps (e : Grid) (B : bag) (F : offer) (D : (All) → offer) :=
  ∀ u X, PairBalance.test k (D u) X =
    UniformCharge.eval k F X * clear k (A e u) (B X)

theorem tagger (e : Grid) (t : Ks) (μ : ProbComp (Batch)) (hμ : OuterLWE.Factors k d μ)
    (Y' : Batch) (hy : Y' ∈ support μ) :
    ∃ (tag : (All) → Labels) (base : (Labels) → Obs),
      ∀ u, Y' (liftKey t e u) = base (tag u) := by
  obtain ⟨C,f,hf⟩ := hμ _ hy
  let S : Finset Rows := Finset.univ.powersetCard n
  have hs : ∀ U ∈ S, U.card = n := fun _ h ↦ (Finset.mem_powersetCard.mp h).2
  obtain ⟨p,g',hp⟩ := FreeSet.label t C hs
  have hu (u : All) : A e u ∈ S :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [positions]⟩
  refine ⟨fun u ↦ p ⟨A e u,hu u⟩,fun a ↦ f (g' a),fun u ↦ ?_⟩
  rw [hf]
  exact congrArg f (hp ⟨A e u,hu u⟩)

theorem eval_unit (F : offer) (z : Obs) : |UniformCharge.eval k F z| ≤ 1 := by
  unfold UniformCharge.eval
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem point {a : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    (e : Grid) (t : Ks) (μ : ProbComp (Batch)) (hμ : OuterLWE.Factors k d μ)
    (B : bag) (F : offer) (D : (All) → offer) (hg : Keeps k e B F D)
    (l : Bool) (Z : (Rot) → Obs) (Y' : Batch) (hy : Y' ∈ support μ) :
    |𝔼 u, FourProbe.read k (liftKey t e u) l (fun x ↦
      PairBalance.test k (D u) (Y' (liftKey t e u) + Z x))| ≤ PhaseBudget.bill k n a := by
  obtain ⟨tag,base,he⟩ := tagger k e t μ hμ Y' hy
  have hl : Fintype.card (Labels) ≤ (2*n+1)^d := by simp
  unfold Keeps at hg
  simp only [he,hg]
  exact real_bound k hk hn e t hl tag (fun j x ↦ B (base j + Z x))
    (fun j x ↦ UniformCharge.eval k F (base j + Z x))
    (fun _ _ ↦ eval_unit k F _) l

end

/-! ## Signed comparison with a common projection law -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Rot" => Fin (dimension k) → Fin 4
local notation "Batch" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "µ" => noise k

variable {n : ℕ}
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "d" => FreeSet.aux k
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))

variable {a : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)

include hk hn in
theorem projected (e : Grid) (t : Ks) (μ : ProbComp (Batch)) (hμ : OuterLWE.Factors k d μ)
    (B : bag) (F : offer) (D : (All) → offer) (hg : Keeps k e B F D)
    (l : Bool) (Z : (Rot) → Obs) :
    |𝔼 u, FourProbe.read k (liftKey t e u) l (fun x ↦
      predicted k μ (D u) (liftKey t e u) (Z x))| ≤ PhaseBudget.bill k n a := by
  let f := fun (Y' : Batch) (_ : Unit) ↦
    𝔼 u, FourProbe.read k (liftKey t e u) l
      (fun x ↦ PairBalance.test k (D u) (Y' (liftKey t e u) + Z x))
  have hb : (𝔼 _ : Unit, |expectation μ (fun Y' ↦ f Y' ())|) ≤ PhaseBudget.bill k n a :=
    LocalReserve.convex μ f (fun Y' hy ↦ by
      unfold f
      rw [Finset.expect_const Finset.univ_nonempty]
      exact point k hk hn e t μ hμ B F D hg l Z Y' hy)
  rw [Finset.expect_const Finset.univ_nonempty] at hb
  refine le_trans (le_of_eq (congrArg abs ?_)) hb
  simp only [f,FourProbe.read,OuterLWE.predicted,expectation,Finset.mul_sum,
    Finset.expect_sum_comm,Finset.mul_expect]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦
    Finset.expect_congr rfl fun _ _ ↦ mul_left_comm _ _ _

include hk hn in
theorem comparison (e : Grid) (t : Ks) (μ : ProbComp (Batch)) (hμ : OuterLWE.Factors k d μ)
    (B : bag) (F : offer) (D : (All) → offer) (hg : Keeps k e B F D)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ u s z, |value k µ (D u) s z - predicted k μ (D u) s z| ≤ ε)
    (z : Obs) :
    |𝔼 u, (value k µ (D u) (liftKey t e u) z - score (GSWOneCircular.ideal g N pub) (D u))| ≤
      FourProbe.cost k (ε + PhaseBudget.bill k n a) := by
  refine FourProbe.compare k (fun u ↦ liftKey t e u) D ?_
    (add_nonneg hε (PhaseBudget.nonnegative k hk.2.2.1 _)) z
  intro c j y l v
  let Z := fun x ↦ y + FourProbe.add k c j x v
  let T := fun u ↦ FourProbe.read k (liftKey t e u) l
    (fun x ↦ predicted k μ (D u) (liftKey t e u) (Z x))
  have ht : |𝔼 u, T u| ≤ PhaseBudget.bill k n a := projected k hk hn e t μ hμ B F D hg l Z
  have hl (p q : ℝ) : |p| ≤ |p-q| + |q| := by
    simpa only [sub_add_cancel] using abs_add_le (p-q) q
  refine (hl _ (𝔼 u, T u)).trans (add_le_add ?_ ht)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  exact FourProbe.continuity k (liftKey t e u) l _ _ fun x ↦ hc u _ (Z x)

end

section
variable (k : ℕ)
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "AllAt" n:arg => Fin n → Fin (2*(k+1)^4)
local notation "GridAt" n:arg => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))

def Bound (b : ℕ) (ε : ℝ) :=
  ∀ {a : ℝ} {n : ℕ}, PhaseBudget.Ready k a → PhaseBudget.Fits k n →
    ∀ (e : GridAt n) (t : Ks) (B : bag) (F : offer) (D : (AllAt n) → offer),
      Keeps k e B F D → (∀ u, Mixture wire (D u) b) → ∀ z : Obs,
        |𝔼 u, (value k µ (D u) (FreshSphere.flip t (positions k (ExposedGroups.selected k e u))) z -
          score fair (D u))| ≤ FourProbe.cost k (ε + PhaseBudget.bill k n a)

theorem finite {b : ℕ} {ε : ℝ}
    (hc : ∀ F : offer, Mixture wire F b → LabeledProjection.Simulates k F ε) :
    0 ≤ ε ∧ Bound k b ε := by
  have he : 0 ≤ ε :=
    (abs_nonneg _).trans (hc _ (ShiftBounds.constant k true b) (fun _ ↦ true) 0)
  refine ⟨he,?_⟩
  intro a n hk hn e t B F D hg hd z
  exact comparison k hk hn e t _
    (OuterLWE.factors k µ (FreeSet.index k) (FreeSet.aux k)) B F D hg he (fun u ↦ hc _ (hd u)) z

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index FreeSet.aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 0 ≤ ε i ∧ Bound i (P.eval i) (ε i) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl P
  exact ⟨ε,he,fun i ↦ finite i (hc i)⟩

end FormalProof4FHE.LWE.GSWOneCircular.PhaseGroups
