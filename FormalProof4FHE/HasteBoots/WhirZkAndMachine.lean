module
public import FormalProof4FHE.HasteBoots.InputIndexedOracle
public import FormalProof4FHE.HasteBoots.WhirRomSecurity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirZkAndMachine

open MeasureTheory ProbabilityTheory
open FormalProof4FHE.HasteBoots.InputIndexedOracle
open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.WhirSoundness
open FormalProof4FHE.HasteBoots.WhirPbsSoundness
open FormalProof4FHE.HasteBoots.WhirRomSecurity

noncomputable section

/-! ### 1. Concrete `Tape × World` SHA-512 Collision Bound & WHIR ROM Machine Theorem -/

/-- The concrete SHA-512 collision event for a tape-indexed `Q`-query input schedule
    on the product ROM probability space `Tape × World`. -/
def TapeSha512Collision {Tape : Type} {Q : ℕ} (inputs : Tape → Fin Q → Input) : Set (Tape × World) :=
  {e | ∃ i j : Fin Q, inputs e.1 i ≠ inputs e.1 j ∧
        sha512 e.2 (inputs e.1 i) = sha512 e.2 (inputs e.1 j)}

/-- Measurability of the concrete SHA-512 collision event for a fixed tape `t`. -/
lemma sha512_collision_measurable {Q : ℕ} (inputs : Fin Q → Input) :
    MeasurableSet
      {w : World | ∃ i j : Fin Q, inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} := by
  have heq :
      {w : World | ∃ i j : Fin Q, inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} =
      ⋃ i : Fin Q, ⋃ j : Fin Q,
        {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} := by
    ext w
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases hne : inputs i ≠ inputs j
  · have : {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} =
        {w : World | sha512 w (inputs i) = sha512 w (inputs j)} := by
      ext w; simp [hne]
    rw [this]
    exact measurableSet_eq_fun (hash_measurable (inputs i)) (hash_measurable (inputs j))
  · have : {w : World | inputs i ≠ inputs j ∧ sha512 w (inputs i) = sha512 w (inputs j)} = ∅ := by
      ext w; simp [hne]
    rw [this]
    exact MeasurableSet.empty

/-- Direct product-measure SHA-512 collision bound on `coins.prod law` for any
    probability measure `coins : Measure Tape` and any measurable tape-indexed
    `Q`-query schedule (discharging `hcoll` directly from `InputIndexedOracle.law`). -/
theorem tape_sha512_collision_bound {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (inputs : Tape → Fin Q → Input)
    (hmeas : MeasurableSet (TapeSha512Collision inputs)) :
    (coins.prod law) (TapeSha512Collision inputs) ≤
      ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := by
  rw [Measure.prod_apply hmeas]
  calc
    ∫⁻ t, law (Prod.mk t ⁻¹' TapeSha512Collision inputs) ∂coins
        ≤ ∫⁻ _t, ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) ∂coins := by
          refine lintegral_mono fun t => ?_
          exact sha512_q_query_collision_bound (inputs t)
    _ = ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- Concrete WHIR ROM machine 128-bit security theorem (`blowup = 8, t_0 = 92`,
    `GoldilocksExtension4`) with the SHA-512 collision bound discharged directly
    from `InputIndexedOracle.law` on `Tape × World`. -/
theorem whir_machine_blowup8_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0PbsSchedule goldRole1PbsSchedule
          goldRole2PbsSchedule goldRole3PbsSchedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  whirPbs_blowup8_rom_128 coins hQ forged (TapeSha512Collision inputs) rbrFlipEvent
    hcover (tape_sha512_collision_bound coins inputs hcoll_meas) hflip

/-- Concrete WHIR ROM machine 128-bit security theorem (`blowup = 4, t_0 = 146`,
    `GoldilocksExtension4`) with the SHA-512 collision bound discharged directly
    from `InputIndexedOracle.law` on `Tape × World`. -/
theorem whir_machine_blowup4_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0Blowup4Schedule goldRole1Blowup4Schedule
          goldRole2Blowup4Schedule goldRole3Blowup4Schedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  whirPbs_blowup4_rom_128 coins hQ forged (TapeSha512Collision inputs) rbrFlipEvent
    hcover (tape_sha512_collision_bound coins inputs hcoll_meas) hflip

/-- Concrete WHIR ROM machine 128-bit security theorem (`blowup = 4, t_0 = 146, k = 5, s = 3`,
    `GoldilocksExtension4`) with the SHA-512 collision bound discharged directly
    from `InputIndexedOracle.law` on `Tape × World`. -/
theorem whir_machine_fast_blowup4_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((whirPbsTotalRbrError
          goldRole0FastBlowup4Schedule goldRole1FastBlowup4Schedule
          goldRole2FastBlowup4Schedule goldRole3FastBlowup4Schedule goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  whirPbs_fast_blowup4_rom_128 coins hQ forged (TapeSha512Collision inputs) rbrFlipEvent
    hcover (tape_sha512_collision_bound coins inputs hcoll_meas) hflip

/-! ### 2. Formal Honest-Verifier Zero-Knowledge (HVZK) Perfect Hiding Theorem -/

/-- Masking map `r ↦ f + ρ • r` used by ZK-WHIR (`prove_zk`). -/
def zkMaskMap {F : Type*} [Field F] {n : ℕ} (f : Fin n → F) (ρ : F) :
    (Fin n → F) → (Fin n → F) :=
  fun r i => f i + ρ * r i

/-- For any fixed secret witness `f` and any nonzero challenge `ρ ≠ 0`,
    `zkMaskMap f ρ` is an explicit bijection on `Fin n → F`. -/
def zkMaskEquiv {F : Type*} [Field F] {n : ℕ} (f : Fin n → F) (ρ : F) (hρ : ρ ≠ 0) :
    (Fin n → F) ≃ (Fin n → F) where
  toFun := zkMaskMap f ρ
  invFun := fun y i => ρ⁻¹ * (y i - f i)
  left_inv := fun r => by
    funext i
    simp [zkMaskMap, hρ]
  right_inv := fun y => by
    funext i
    simp [zkMaskMap, mul_inv_cancel_left₀ hρ]

/-- Exact HVZK perfect hiding theorem: for ANY secret witness `f : Fin n → F` and
    ANY nonzero challenge `ρ ≠ 0`, the distribution of the masked polynomial
    `f + ρ * r` under a uniform random blinding polynomial `r ← uniformOn Set.univ`
    equals `uniformOn Set.univ` — identically matching the witness-independent simulator. -/
theorem whir_zk_perfect_hiding {F : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {n : ℕ} (f : Fin n → F) (ρ : F) (hρ : ρ ≠ 0) :
    (uniformOn (Set.univ : Set (Fin n → F))).map (zkMaskMap f ρ) =
      uniformOn (Set.univ : Set (Fin n → F)) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs]
  rw [uniformOn, cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter,
    Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 2
  have hequiv : ((zkMaskMap f ρ ⁻¹' s : Set (Fin n → F))) ≃ (s : Set (Fin n → F)) :=
    { toFun := fun ⟨r, hr⟩ => ⟨zkMaskMap f ρ r, hr⟩
      invFun := fun ⟨y, hy⟩ => ⟨(zkMaskEquiv f ρ hρ).symm y, by
        change zkMaskMap f ρ ((zkMaskEquiv f ρ hρ).symm y) ∈ s
        have h : zkMaskMap f ρ ((zkMaskEquiv f ρ hρ).symm y) = y :=
          (zkMaskEquiv f ρ hρ).apply_symm_apply y
        rw [h]
        exact hy⟩
      left_inv := fun ⟨r, _⟩ => by
        apply Subtype.ext
        exact (zkMaskEquiv f ρ hρ).symm_apply_apply r
      right_inv := fun ⟨y, _⟩ => by
        apply Subtype.ext
        exact (zkMaskEquiv f ρ hρ).apply_symm_apply y }
  have h1 : (Set.toFinite (zkMaskMap f ρ ⁻¹' s)).toFinset.card = Nat.card (zkMaskMap f ρ ⁻¹' s) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Set.Finite.mem_toFinset _))
  have h2 : (Set.toFinite s).toFinset.card = Nat.card s := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Set.Finite.mem_toFinset _))
  rw [h1, h2, Nat.card_congr hequiv]

/-- Corollary (HVZK Simulator Exact Indistinguishability): for ANY two secret witnesses
    `f₁, f₂ : Fin n → F` and ANY post-processing view function `view : (Fin n → F) → α`
    (e.g., all WHIR sumcheck messages, OOD evaluations, and opened coset values),
    the real prover's view distribution is IDENTICAL for `f₁` and `f₂` and equals
    the witness-free simulator's distribution `(uniformOn Set.univ).map view`. -/
theorem whir_zk_simulator_exact {F α : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [MeasurableSpace α]
    {n : ℕ} (f : Fin n → F) (ρ : F) (hρ : ρ ≠ 0)
    (view : (Fin n → F) → α) (hview : Measurable view) :
    (uniformOn (Set.univ : Set (Fin n → F))).map (view ∘ zkMaskMap f ρ) =
      (uniformOn (Set.univ : Set (Fin n → F))).map view := by
  rw [← Measure.map_map hview (measurable_of_finite _), whir_zk_perfect_hiding f ρ hρ]

end

end FormalProof4FHE.HasteBoots.WhirZkAndMachine
