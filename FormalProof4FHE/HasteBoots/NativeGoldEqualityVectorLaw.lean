module
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.CausalStreamExposure
public import FormalProof4FHE.HasteBoots.NativeGoldBatchFamilyAvailability
public import FormalProof4FHE.HasteBoots.PackedZeroEquality
@[expose] public section

/-! The single ZeroCheck's base-field equality vector consists of independent
rows in native contiguous order. This is not cubic extension assembly. Bounds
apply at an actual first stream read to slices already fixed at that read;
application source association and cached-prequery coverage remain separate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscript (FieldPhase)
open InputIndexedOracle (World law)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

def points (width vars : ℕ) : (Fin (width*vars) → Goldilocks) ≃ (Fin width → Fin vars → Goldilocks) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Goldilocks)).trans (Equiv.curry _ _ _)

theorem points_apply (width vars : ℕ) (values : Fin (width*vars) → Goldilocks) (point : Fin width) (coordinate : Fin vars) :
    points width vars values point coordinate = values (finProdFinEquiv (point,coordinate)) := rfl

theorem uniform_points (width vars : ℕ) (event : (Fin width → Fin vars → Goldilocks) → Prop) :
    Pr{let values ← $ᵗ (Fin (width*vars) → Goldilocks)}[event (points width vars values)] =
      Pr{let values ← $ᵗ (Fin width → Fin vars → Goldilocks)}[event values] :=
  SampleableType.prEvent_uniformSample_equiv (points width vars) event

def values (width vars budget : ℕ) (phase : FieldPhase) (world : World) : Option (Fin width → Fin vars → Goldilocks) :=
  (NativeFieldVectorLaw.values goldilocksModulus budget (width*vars) phase world).map (points width vars)

def Miss {width vars : ℕ} (slices : Bool × Fin width → PackedZeroEquality.Cell vars → Goldilocks)
    (points : Fin width → Fin vars → Goldilocks) : Prop :=
  ∃ selected, (∃ cell, slices selected cell ≠ 0) ∧
    ∀ point, MvPolynomial.eval (points point) (MvPolynomial.MLE (slices selected)) = 0

theorem slice_bound (width vars : ℕ) (slice : PackedZeroEquality.Cell vars → Goldilocks)
    (nonzero : ∃ cell, slice cell ≠ 0) :
    Pr{let values ← $ᵗ (Fin width → Fin vars → Goldilocks)}[
      ∀ point, MvPolynomial.eval (values point) (MvPolynomial.MLE slice) = 0] ≤
        ((vars : ENNReal) / (goldilocksModulus : ℕ))^width := by
  simpa only [PackedZeroEquality.weighted_sum,NativeFields.goldilocks_card] using
    PackedZeroEquality.points_bound (k := width) slice nonzero

theorem uniform_miss_bound (width vars : ℕ) (slices : Bool × Fin width → PackedZeroEquality.Cell vars → Goldilocks) :
    Pr{let values ← $ᵗ (Fin (width*vars) → Goldilocks)}[Miss slices (points width vars values)] ≤
      (2*width : ℕ)*((vars : ENNReal)/(goldilocksModulus : ℕ))^width := by
  rw [uniform_points]
  have bounded := prEvent_exists_le_card_mul ($ᵗ (Fin width → Fin vars → Goldilocks) : ProbComp _)
    (fun selected values => (∃ cell, slices selected cell ≠ 0) ∧
      ∀ point, MvPolynomial.eval (values point) (MvPolynomial.MLE (slices selected)) = 0) (ε := ((vars : ENNReal)/(goldilocksModulus : ℕ))^width) (by
        intro selected
        by_cases nonzero : ∃ cell, slices selected cell ≠ 0
        · exact (prEvent_mono _ _ _ (fun _ checked => checked.2)).trans (slice_bound width vars (slices selected) nonzero)
        · simp only [nonzero,false_and,prEvent_false]
          exact zero_le)
  change Pr{let values ← $ᵗ (Fin width → Fin vars → Goldilocks)}[
    ∃ selected, (∃ cell, slices selected cell ≠ 0) ∧
      ∀ point, MvPolynomial.eval (values point) (MvPolynomial.MLE (slices selected)) = 0] ≤ _
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using bounded

theorem eventual_miss_bound {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past) (world : World)
    (dummy : NativeRootMessage.Digest) (width vars : ℕ) (phase : FieldPhase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some phase.pending.input)
    (slices : Bool × Fin width → PackedZeroEquality.Cell vars → Goldilocks) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ budget, (values width vars budget phase other).elim False (Miss slices)} ≤
        (2*width : ℕ)*((vars : ENNReal)/(goldilocksModulus : ℕ))^width := by
  have sampled := NativeFieldVectorLaw.eventual_le_uniform replay world NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (past world).run.2)
    (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (past world).run.2)
    goldilocksModulus (by decide +kernel) (width*vars) phase
    (CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length)
    (fun coefficients => Miss slices (points width vars coefficients))
  simpa only [values,Option.elim_map,Function.comp_def] using sampled.trans (uniform_miss_bound width vars slices)

theorem production_rate :
    (2*4 : ℕ)*((8 : ENNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : ENNReal)^240 := by
  have finite : (8 : NNReal)*((8 : NNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : NNReal)^240 := by
    rw [←NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  rw [show (2*4 : ℕ) = 8 from rfl]
  have modulus : (goldilocksModulus : NNReal) ≠ 0 := by
    norm_num [NativeFields.goldilocksModulus]
  have power : (2 : NNReal)^240 ≠ 0 := pow_ne_zero _ (by norm_num)
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div modulus,ENNReal.coe_div power,
    ENNReal.coe_ofNat,ENNReal.coe_natCast,ENNReal.coe_one,Nat.cast_ofNat] using (ENNReal.coe_le_coe.mpr finite)

end
end FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw
