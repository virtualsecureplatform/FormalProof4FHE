import FormalProof4FHE.LWE.GSWOneCircularPairedAverageBound

/-! # Averaging the transposed LWE experiment with a free projection -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedAverage

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open Restriction (Masks)
open BoundedMoment
open NativeBias (coins iid_average uniform_average)
open PairedCompression
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "V" => Fin d → ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Second" => Fin n → Bits d × (Long) × (Long)
local notation "Table" => Bits n → (Fin n → Fin d → ZMod q) → (Fin d → ZMod q) → ℝ
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Out" => NativeCoupled.joint (batch q n ((n+1)*m) w)
local notation "Intv" => UniformInterval.sample q
local notation "half" k:arg => (1 / 2 : ℝ)^k
open PairedRows (factor errors circuitCost SingleBound error_bound)

/-! ## The mean response to one free projection -/

/-- Leave the second projection free. Both displayed matrices still include
their errors. Only the response calculation uses the clean factors. -/
noncomputable def point (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (s : K) (X : Key) (u : V) (e f : Long) :=
  let Z := compress H a X Y D C
  translated E F s Z.1 Z.2
    ((binaryEmbed s ᵥ* embed Y) ᵥ* across a (Matrix.of X * H) + e)
    (spread Y (u ᵥ* H) + f)

omit [NeZero q] in
theorem point_eq (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (s t : K) (X : Key) (e f : Long) :
    point E F H a Y D C s X (binarySubsetSum X t) e f =
      splice E F (compress H a X Y D C) (compress H a X Y 0 0) s t e f := by
  rw [splice_eq,HelperEntropy.subset_eq]
  rfl

omit [NeZero q] in
theorem point_unit (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (s : K) (X : Key) (u : V) (e f : Long) :
    |point E F H a Y D C s X u e f| ≤ 1 := by
  unfold point translated Sketch.accept
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

noncomputable def partialMean (χ η : ProbComp Q) (E : Box) (F : Reader) (y : Second) :
    Table :=
  fun s X u ↦ 𝔼 a : Base, expectation (ProbComp.sampleIID n (coins d ((d+1)*m) χ)) fun x ↦
    𝔼 H, noiseMean η (point E F H a (factor y) (errors x) (errors y) s X u)

variable (d) in
/-- Average every input other than the binary source, the uniform matrix,
and the vector used in place of its product with a second secret. -/
noncomputable def profile (χ η : ProbComp Q) (E : Box) (F : Reader) : Table :=
  fun s X u ↦ expectation (ProbComp.sampleIID n (coins d ((n+1)*m) χ)) fun y ↦
    partialMean χ η E F y s X u

theorem partial_unit (χ η : ProbComp Q) (E : Box) (F : Reader) (y : Second)
    (s : K) (X : Key) (u : V) : |partialMean χ η E F y s X u| ≤ 1 := by
  refine mean_unit _ fun a ↦ weighted_unit _ _ fun x ↦ mean_unit _ fun H ↦ ?_
  exact weighted_unit _ _ fun f ↦ weighted_unit _ _ fun e ↦ point_unit _ _ _ _ _ _ _ _ _ _ _ _

theorem profile_unit (χ η : ProbComp Q) (E : Box) (F : Reader) (s : K) (X : Key) (u : V) :
    |profile d χ η E F s X u| ≤ 1 :=
  weighted_unit (ProbComp.sampleIID n (coins d ((n+1)*m) χ))
    (fun y ↦ partialMean χ η E F y s X u) fun y ↦ partial_unit χ η E F y s X u

/-! ## From a description of the shift to a bound on the averaged response -/

variable {L : Type} [Fintype L]

omit [NeZero q] [Fintype L] in
theorem point_label (E : Box) (F : Reader) (H : Seeds) (a : Base)
    (Y : Project) (D : Thin) (C : Wide) (z : K → L) (hz : Covers E F z)
    (s t : K) (h : z s = z t) (hc : counts Y s = counts Y t) (X : Key) (u : V) :
    point E F H a Y D C s X u = point E F H a Y D C t X u := by
  funext e f
  simp only [point,hz s t h,counts_eq,hc]

theorem partial_labels (χ η : ProbComp Q) (E : Box) (F : Reader)
    (y : Second) (z : K → L) (hz : Covers E F z) {k : ℕ}
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    Light k (partialMean χ η E F y) := by
  let label := fun s ↦ (z s,counts (factor y) s)
  have he (s t) (h : label s = label t) : partialMean χ η E F y s = partialMean χ η E F y t := by
    funext X u
    have hp := Prod.mk.inj h
    simp only [partialMean,point_label E F _ _ (factor y) _ _ z hz s t hp.1 hp.2]
  refine light_of_rank _ (partial_unit χ η E F y)
    (rank_of_labels _ label fun s t h ↦ congrArg center (he s t h)) ?_
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] using hc

theorem controlled_of_labels (χ η : ProbComp Q) (E : Box) (F : Reader)
    (z : K → L) (hz : Covers E F z) {k : ℕ}
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    Controlled k (profile d χ η E F) :=
  ⟨Second,inferInstance,ProbComp.sampleIID n (coins d ((n+1)*m) χ),
    partialMean χ η E F,fun y ↦ partial_labels χ η E F y z hz hc,fun _ _ _ ↦ rfl⟩

/-! ## Putting back a projected binary secret -/

noncomputable def sampled (J : Table) (s t : K) :=
  𝔼 X, J s X (binarySubsetSum X t)

theorem integrated (χ η : ProbComp Q) (E : Box) (F : Reader)
    (y : Second) (s t : K) :
    sampled (partialMean χ η E F y) s t =
      𝔼 a : Base, expectation (ProbComp.sampleIID n (coins d ((d+1)*m) χ)) fun x ↦
        𝔼 H, clean η E F H a (factor y) (errors x) (errors y) s t := by
  rw [sampled]
  have h (H : Seeds) (a : Base) (D : Thin) (X : Key) :
      point E F H a (factor y) D (errors y) s X (binarySubsetSum X t) =
      splice E F (compress H a X (factor y) D (errors y)) (compress H a X (factor y) 0 0) s t :=
    funext fun e ↦ funext fun f ↦ point_eq _ _ _ _ _ _ _ _ _ _ _ _
  simp only [partialMean,h]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [swap]
  apply congrArg (expectation _)
  funext x
  rw [Finset.expect_comm]
  rfl

theorem integrated_full (χ η : ProbComp Q) (E : Box) (F : Reader) (s t : K) :
    sampled (profile d χ η E F) s t =
      expectation (ProbComp.sampleIID n (coins d ((n+1)*m) χ)) fun y ↦
        𝔼 a : Base, expectation (ProbComp.sampleIID n (coins d ((d+1)*m) χ)) fun x ↦
          𝔼 H, clean η E F H a (factor y) (errors x) (errors y) s t := by
  simp only [sampled,profile,swap,← integrated χ η E F]

/-! ## Comparison for each fixed pair of secrets -/

theorem compare_fixed (χ : ProbComp Q) (r t p : ℕ) (E : Box) (F : Reader)
    (hp : ∀ v ∈ support χ, (mag v).natAbs ≤ p) (s u : K) :
    |PairedRows.compressed d χ (Intv r t) E F s u -
      sampled (profile d χ (Intv r t) E F) s u| ≤ errorCost n d m r t p := by
  rw [integrated_full,PairedRows.compressed]
  refine iid_average _ _ _ fun y hy ↦ uniform_average _ _ fun a ↦
    iid_average _ _ _ fun x hx ↦ uniform_average _ _ fun H ↦ ?_
  exact uniform_average _ _ fun X ↦
    restore_bound r t p E F H a X _ _ _ (error_bound χ hp x hx) (error_bound χ hp y hy) s u

theorem compare_sample (hq : q = 2^w) (χ : ProbComp Q) (r t p : ℕ) (E : Box) (F : Reader)
    (hp : ∀ v ∈ support χ, (mag v).natAbs ≤ p)
    {b : ℕ} (hf : Mixture Out F b) {δ : ℝ}
    (h₁ : SingleBound χ d ((d+1)*m) w (circuitCost n d m w + b) δ)
    (h₂ : SingleBound χ d ((n+1)*m) w (circuitCost n d m w + b) δ) (s u : K) :
    |NativeCoupled.sample (Intv r t) E F s u - sampled (profile d χ (Intv r t) E F) s u| ≤
      n*δ + n*δ + errorCost n d m r t p := by
  refine (abs_sub_le _ (PairedRows.compressed d χ (Intv r t) E F s u) _).trans
    (add_le_add ?_ (compare_fixed χ r t p E F hp s u))
  rw [abs_sub_comm]
  exact PairedRows.mask_bound hq χ _ E F s u hf h₁ h₂

/-! ## The finite bound in terms of ordinary LWE -/

theorem distance (a b c d : ℝ) {u v : ℝ} (h : |a-c| ≤ u) (g : |b-d| ≤ v) :
    |abs (a-b) - abs (c-d)| ≤ u+v := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [show a-b-(c-d) = (a-c)-(b-d) by ring]
  exact (abs_sub _ _).trans (add_le_add h g)

noncomputable def discrepancy (J : Table) := |linked J - baseline J|

theorem finite (k : ℕ) (hq : q = 2^w) (χ : ProbComp Q) (r t p : ℕ) (E : Box) (F : Reader)
    (hp : ∀ v ∈ support χ, (mag v).natAbs ≤ p)
    (hc : q^d * 2^(2*k) ≤ 2^n)
    {b : ℕ} (hf : Mixture Out F b) {δ : ℝ}
    (h₁ : SingleBound χ d ((d+1)*m) w (circuitCost n d m w + b) δ)
    (h₂ : SingleBound χ d ((n+1)*m) w (circuitCost n d m w + b) δ) :
    |abs ((𝔼 s, NativeCoupled.sample (Intv r t) E F s s) -
      𝔼 u, 𝔼 s, NativeCoupled.sample (Intv r t) E F s u) -
      discrepancy (profile d χ (Intv r t) E F)| ≤
      (n*δ + n*δ) + switchCost k n d m r t p + (n*δ + n*δ) := by
  let J := profile d χ (Intv r t) E F
  have hb := compare_sample hq χ r t p E F hp hf h₁ h₂
  let R := fun s u ↦ NativeCoupled.sample (Intv r t) E F s u
  let b₀ := n*δ + n*δ + errorCost n d m r t p
  have ha : |(𝔼 s, R s s) - linked J| ≤ b₀ := uniform_average _ _ fun s ↦ hb s s
  have hi : |(𝔼 u, 𝔼 s, R s u) - baseline J| ≤ b₀ + half k := by
    rw [Finset.expect_comm]
    refine (abs_sub_le _ (separateKey J) _).trans (add_le_add ?_ ?_)
    · exact uniform_average _ _ fun s ↦ uniform_average _ _ (hb s)
    exact independent k J (profile_unit _ _ _ _)
      (by simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using hc)
  refine (distance _ _ _ _ ha hi).trans ?_
  unfold switchCost b₀
  linarith only [show (0:ℝ) ≤ half k by positivity]

end FormalProof4FHE.LWE.GSWOneCircular.PairedAverage
