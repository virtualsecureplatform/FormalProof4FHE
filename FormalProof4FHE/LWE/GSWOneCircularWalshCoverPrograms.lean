import FormalProof4FHE.LWE.GSWOneCircularWalshCoverSecurity

/-! # Adaptive orientation queries from a collection of parity lists -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshCover

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open WalshBand (band middle cut_square contrast retained scale_cancel)
open WalshTree (Bound radius radius_bound mean_radius Stable)
open Filter

/-! ## Success paths and sums over parity lists -/

section

variable {n r m b u h a w : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}

theorem cover_of_union {J : Type} [Fintype J] (Z : Finset K) (S : J → Finset K)
    (hc : Fintype.card J ≤ 2^(2*a))
    (hi : ∀ i, ∃ I : Coords, r ≤ I.card ∧ Determines I (S i))
    (hz : ∀ w ∈ Z, ∃ i, w ∈ S i) : Cover r a Z := by
  choose I hi using hi
  refine ⟨J,inferInstance,fun _ ↦ 1,I,S,by simp,?_,hi,?_⟩
  · rw [mul_comm 2 a,pow_mul] at hc
    simpa using (Nat.cast_le (α := ℝ)).mpr hc
  intro w hw
  obtain ⟨i,hi⟩ := hz w hw
  exact (show (1:ℝ) ≤ if w ∈ S i then 1 else 0 by simp [hi]).trans
    (Finset.single_le_sum (f := fun i ↦ if w ∈ S i then (1:ℝ) else 0)
      (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ i))

theorem includes_band (f : Fn) : band f ⊆ spectrum f := by
  intro w hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro hn
  have h := (WalshBand.band_iff _ _).mp hw
  norm_num [hn] at h

theorem frequency {J : Type} [Fintype J] (f : Fn) (g : J → Fn)
    (he : ∀ s, f s = ∑ i, g i s) (w : K) (hw : w ∈ spectrum f) :
    ∃ i, w ∈ spectrum (g i) := by
  by_contra! hn
  have hz (i : J) : coefficient (g i) w = 0 := by simpa [WalshProduct.spectrum] using hn i
  have hu : coefficient f w = ∑ i, coefficient (g i) w := by
    simp only [coefficient,he,Finset.mul_sum,Finset.expect_sum_comm]
  exact (Finset.mem_filter.mp hw).2 (by simp [hu,hz])

/-- No bound on the size or sign of any summand is required. -/
def ParitySum (m a : ℕ) (f : Fn) :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (Bits n → ℝ)),
    Fintype.card J ≤ 2^(2*a) ∧ (∀ i, Reads m (g i)) ∧ ∀ s, f s = ∑ i, g i s

theorem ParitySum.cover {f : Fn} (h : ParitySum m a f) (hm : m + r ≤ n) : Cover r a (band f) := by
  obtain ⟨J,hJ,g,hc,hi,he⟩ := h
  exact cover_of_union _ (fun i ↦ spectrum (g i)) hc (fun i ↦ of_reads hm (hi i))
    fun w hw ↦ frequency f g he w (includes_band f hw)

/-- For each successful input, the questions on its path can be generated
from one listed collection of parities. Matching the listed answers must
preserve both the list index and the response. -/
def Paths (m a : ℕ) (f : Fn) :=
  ∃ (J : Type) (_ : Fintype J) (Z : J → Fin m → Bits n) (index : Bits n → J),
    Fintype.card J ≤ 2^(2*a) ∧ ∀ s, f s ≠ 0 → ∀ t,
      (∀ j, walsh (Z (index s) j) s = walsh (Z (index s) j) t) →
        index s = index t ∧ f s = f t

theorem Paths.sum {f : Fn} (h : Paths m a f) : ParitySum m a f := by
  obtain ⟨J,hJ,Z,index,hc,hs⟩ := h
  let g (i : J) (s : K) := if index s = i then f s else 0
  refine ⟨J,hJ,g,hc,?_,by simp [g]⟩
  intro i
  have same (s t : K) (h : g i s ≠ 0)
      (he : ∀ j, walsh (Z i j) s = walsh (Z i j) t) : g i s = g i t := by
    have hi : index s = i := by by_contra hn; simp [g,hn] at h
    have hn : f s ≠ 0 := by simpa [g,hi] using h
    obtain ⟨hu,hf⟩ := hs s hn t (by rwa [hi])
    simp only [g,hu,hf]
  refine ⟨Z i,fun s t he ↦ ?_⟩
  by_cases h₁ : g i s = 0
  · by_cases h₂ : g i t = 0
    · exact h₁.trans h₂.symm
    exact (same t s h₂ (fun j ↦ (he j).symm)).symm
  exact same s t h₁ he

/-- A deterministic decision tree at a fixed normalized view. The next
parity may depend on the entire history, including previous answers. -/
inductive Program (n : ℕ)
  | done (result : ℝ)
  | ask (question : Bits n) (yes no : Program n)

noncomputable def run (s : K) : Program n → List K × ℝ
  | .done y => ([],y)
  | .ask q p v =>
      let z := if walsh q s = 1 then run s p else run s v
      (q :: z.1,z.2)

theorem replay (p : Program n) (s t : K)
    (he : ∀ q ∈ (run s p).1, walsh q s = walsh q t) :
    run s p = run t p := by
  induction p with
  | done => rfl
  | ask q p v hp hv =>
    have hq := he q (by simp [run])
    by_cases hy : walsh q t = 1
    · simp only [run,hq,hy,ite_true] at he ⊢
      rw [hp (fun z hz ↦ he z (List.mem_cons_of_mem _ hz))]
    · simp only [run,hq,hy,ite_false] at he ⊢
      rw [hv (fun z hz ↦ he z (List.mem_cons_of_mem _ hz))]

/-- Each successful question list must be determined by one of the
allowed sets of answers. Lists can repeat queries and include redundant ones. -/
def Allowed (m a : ℕ) (p : Program n) :=
  ∃ (J : Type) (_ : Fintype J) (Z : J → Fin m → Bits n) (index : List (Bits n) → J),
    Fintype.card J ≤ 2^(2*a) ∧ ∀ s, (run s p).2 ≠ 0 → ∀ t,
      (∀ j, walsh (Z (index (run s p).1) j) s = walsh (Z (index (run s p).1) j) t) →
        ∀ q ∈ (run s p).1, walsh q s = walsh q t

theorem Allowed.paths {p : Program n} (h : Allowed m a p) :
    Paths m a (fun s ↦ (run s p).2) := by
  obtain ⟨J,hJ,Z,index,hc,hs⟩ := h
  refine ⟨J,hJ,Z,fun s ↦ index (run s p).1,hc,fun s h t he ↦ ?_⟩
  have hh := replay p s t (hs s h t he)
  exact ⟨congrArg (fun z ↦ index z.1) hh,congrArg Prod.snd hh⟩

end

/-! ## Nearly all orientation parities with a bounded collection of lists -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open GSWStoredSecurityView GSWMixedStoredView

theorem sums (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, ParitySum (depth i) (allowance i)
      (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply security hl P d hd
  filter_upwards [h,vanishing 2] with i hi hs
  exact fun X ↦ (hi X).cover (by unfold depth; omega)

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Paths (depth i) (allowance i)
      (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) :=
  sums hl P d hd (h.mono fun _ hi X ↦ (hi X).sum)

theorem programs (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, ∃ p : Program (dimension i),
      Allowed (depth i) (allowance i) p ∧ ∀ s, row i (d i) X s = (run s p).2) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply original hl P d hd
  filter_upwards [h] with i hi
  intro X
  obtain ⟨p,hp,he⟩ := hi X
  rw [funext he]
  exact hp.paths

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshCover
