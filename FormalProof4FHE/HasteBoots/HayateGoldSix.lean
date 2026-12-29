module
public import FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity
public import FormalProof4FHE.HasteBoots.NativeExtensionDescriptor
public import FormalProof4FHE.HasteBoots.WhirGoldFour

@[expose] public section
/-!
# The Goldilocks sextic used by the PQ128 profile

The polynomial, coordinate order and basis descriptor agree with the algebraic
definition in algebra/src/goldilocks/extension.rs. Sampling uses the existing
input-indexed ideal byte stream model. A first unread input must be established
for the chosen field phase. This file makes no assumption of bounded retries.
-/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix

open NativeFields NativeExtensionFields Polynomial
open NativeExtensionDescriptor
open InputIndexedOracle (World law)
open NativeTranscript (FieldPhase)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

abbrev sextic : Goldilocks[X] := X ^ 6 - C 7

/-- The cubic root has norm 7, so it cannot be a square in the cubic field. -/
theorem irreducible : Irreducible sextic := by
  have quadratic : Irreducible (X ^ 2 - C (AdjoinRoot.root goldilocksPolynomial)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b equal
    apply WhirGoldFour.nonsquare (Algebra.norm Goldilocks b)
    rw [← map_pow, equal]
    change Algebra.norm Goldilocks (AdjoinRoot.root ((X : Goldilocks[X]) ^ 3 - C 7)) = 7
    rw [norm_root_X_pow_sub_C (by decide : (3 : ℕ) ≠ 0)]
    norm_num
  change Irreducible (X ^ (2 * 3) - C (7 : Goldilocks))
  exact irreducible_X_pow_mul_sub_C goldilocks_irreducible quadratic

instance : Fact (Irreducible sextic) := ⟨irreducible⟩
abbrev K := AdjoinRoot sextic

def basis : Module.Basis (Fin 6) Goldilocks K :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Goldilocks) (by decide : (6 : ℕ) ≠ 0))).basis.reindex
    (finCongr (by simp))

theorem basis_power (i : Fin 6) : basis i = AdjoinRoot.root sextic ^ i.val := by
  simp only [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

instance : Fintype K := Fintype.ofEquiv (Fin 6 → Goldilocks) basis.equivFun.symm.toEquiv

theorem card : Fintype.card K = LiftWhirAndGkr.goldExt6Size := by
  rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, NativeFields.goldilocks_card,
    Fintype.card_fin]
  rfl

theorem size : 2 ^ 383 < Fintype.card K ∧ Fintype.card K < 2 ^ 384 := by
  rw [card]
  exact Protocol16VirtualAndQromSecurity.pq128_extension_cardinality

instance : CharP K goldilocksModulus :=
  charP_of_injective_algebraMap (algebraMap Goldilocks K).injective goldilocksModulus

/-- Little-endian degree, then the 6 × 6 × 6 base coordinates in monomial
    product order. This is the descriptor absorbed before sampling. -/
theorem descriptor_eq : basisDescriptor basis = descriptor 6 7 := by
  apply basisDescriptor_eq (by decide : 1 < goldilocksModulus) 7 (by decide)
    basis (AdjoinRoot.root sextic) basis_power
  exact root_X_pow_sub_C_pow 6 (7 : Goldilocks)

theorem descriptor_length : (basisDescriptor basis).length = 3464 := by
  rw [descriptor_eq]
  exact tableBytes_length 6 (entry 6 7)

theorem assemble_index {n : ℕ} (flat : Fin (n * 6) → Goldilocks) (i : Fin n) (j : Fin 6) :
    basis.equivFun (CanonicalExtensionSampler.assemble basis flat i) j =
      flat ⟨j.val + 6 * i.val, by omega⟩ :=
  CanonicalExtensionSampler.assemble_coordinate basis flat i j

local instance : SampleableType K := SampleableType.ofFintype _

theorem uniform_vector (n : ℕ) (event : (Fin n → K) → Prop) :
    CanonicalExtensionSampler.eventProbability basis n event =
      Pr{let v ← $ᵗ (Fin n → K)}[event v] :=
  CanonicalExtensionSampler.uniform_values (by decide : 1 < goldilocksModulus) basis n event

open BudgetedUniformSequence

/-- Every finite number of coefficients is eventually accepted under a
    *shared* retry budget. No conditioning on successful termination. -/
theorem mass_limit (u a : ENNReal) (hu : u < 1) (ha : a = 1 - u)
    (bound : ∀ f n, mass u a f n ≤ 1) (n : ℕ) : (⨆ f, mass u a f n) = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    let L := ⨆ f, mass u a f (n+1)
    have hL : L ≤ 1 := iSup_le (fun f => bound f _)
    have step : u * L + a * 1 ≤ L := by
      conv_lhs => rhs; rw [← ih]
      dsimp only [L]
      rw [ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
      apply iSup_le
      intro i
      rw [ENNReal.add_iSup]
      apply iSup_le
      intro j
      refine le_trans ?_ (le_iSup (fun f => mass u a f (n+1)) (max i j + 1))
      change _ ≤ mass u a (max i j + 1) (n+1)
      rw [mass]
      have mono (k : ℕ) : Monotone (fun f => mass u a f k) :=
        monotone_nat_of_le_succ (fun f => mass_step_mono _ _ f k)
      exact add_le_add (mul_le_mul' le_rfl (mono _ (le_max_left _ _)))
        (mul_le_mul' le_rfl (mono _ (le_max_right _ _)))
    have uf := ne_of_lt (hu.trans ENNReal.one_lt_top)
    have lf := ne_of_lt (hL.trans_lt ENNReal.one_lt_top)
    have af : a ≠ ⊤ := ha ▸ ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
    rw [mul_one] at step
    have ht := ENNReal.toReal_mono lf step
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top uf lf) af, ENNReal.toReal_mul, ha,
      ENNReal.toReal_sub_of_le hu.le ENNReal.one_ne_top, ENNReal.toReal_one] at ht
    have ur := (ENNReal.toReal_lt_toReal uf ENNReal.one_ne_top).mpr hu
    rw [ENNReal.toReal_one] at ur
    apply le_antisymm hL
    apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top lf).mp
    rw [ENNReal.toReal_one]
    by_contra! lt
    nlinarith [mul_pos (sub_pos.mpr ur) (sub_pos.mpr lt)]

theorem shared_completion (p : ℕ) (valid : 1 < p) [NeZero p] (n : ℕ) :
    (⨆ f, completion (CanonicalCoefficientVector.scalar p 1) f n) = 1 := by
  let step := CanonicalCoefficientVector.scalar p 1
  let u := RejectionSampling.reject (CanonicalByteSampler.accepted p)
  let a := CanonicalCoefficientVector.completion p 1
  have hu := RejectionSampling.reject_lt_one _ (CanonicalByteSampler.accepted_nonempty p valid)
  have ha : a = 1 - u := by
    simp only [a, u, CanonicalCoefficientVector.completion, CanonicalByteSampler.runPrefix_eq,
      RejectionSampling.success_probability, RejectionSampling.one_sub_reject]
    simp
  have reject : Pr{let v ← step}[v = none] = u := by
    unfold step CanonicalCoefficientVector.scalar
    rw [prEvent_map]
    simp only [Option.map_eq_none_iff, CanonicalByteSampler.runPrefix_eq,
      RejectionSampling.suspended_probability, pow_one]
    rfl
  have eq (f k : ℕ) : completion step f k = mass u a f k := by
    rw [completion_eq_mass step a (CanonicalCoefficientVector.scalar_law p valid 1), reject]
  change (⨆ f, completion step f n) = 1
  simp_rw [eq]
  exact mass_limit u a hu ha
    (fun f k => (eq f k).symm.le.trans (completion_le_one _ _ _)) n

def values (fuel count : ℕ) (phase : FieldPhase) (world : World) : Option (Fin count → K) :=
  (NativeFieldVectorLaw.values goldilocksModulus fuel (count*6) phase world).map
    (CanonicalExtensionSampler.assemble basis)

variable {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (world : World) (phase : FieldPhase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some phase.pending.input)

include replay selected in
theorem conditional_uniform (dummy : NativeRootMessage.Digest) (fuel count : ℕ)
    (event : (Fin count → K) → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values fuel count phase other).elim False event} =
      BudgetedUniformSequence.completion (CanonicalCoefficientVector.scalar goldilocksModulus 1)
        fuel (count*6) * Pr{let v ← $ᵗ (Fin count → K)}[event v] := by
  have native := NativeFieldVectorLaw.conditional_uniform replay world NativeGoldColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (past world).run.2)
    (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (past world).run.2)
    goldilocksModulus (by decide +kernel) fuel (count*6) phase
    (CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length)
    (fun coefficients => event (CanonicalExtensionSampler.assemble basis coefficients))
  rw [CanonicalExtensionSampler.uniform_assembly] at native
  simpa only [values,Option.elim_map,Function.comp_def] using native

include replay selected in
private theorem eventual_le (dummy : NativeRootMessage.Digest) (count : ℕ) (event : (Fin count → K) → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel count phase other).elim False event} ≤
        Pr{let v ← $ᵗ (Fin count → K)}[event v] := by
  have native := NativeFieldVectorLaw.eventual_le_uniform replay world NativeGoldColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (past world).run.2)
    (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (past world).run.2)
    goldilocksModulus (by decide +kernel) (count*6) phase
    (CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length)
    (fun coefficients => event (CanonicalExtensionSampler.assemble basis coefficients))
  rw [CanonicalExtensionSampler.uniform_assembly] at native
  simpa only [values,Option.elim_map,Function.comp_def] using native

include replay selected in
/-- At the first read of a fresh phase the eventual distribution of the
    complete vector is uniform, conditional on the replayable past. -/
theorem eventual_uniform (count : ℕ) (event : (Fin count → K) → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel count phase other).elim False event} =
        Pr{let v ← $ᵗ (Fin count → K)}[event v] := by
  apply le_antisymm (eventual_le step replay world phase selected (fun _ => 0) count event)
  have massOne := shared_completion goldilocksModulus (by decide) (count*6)
  conv_lhs => rw [← one_mul (Pr{let v ← $ᵗ (Fin count → K)}[event v]), ← massOne,
    ENNReal.iSup_mul]
  apply iSup_le
  intro f
  rw [← conditional_uniform step replay world phase selected (fun _ => 0) f count event]
  exact measure_mono (fun _ member => ⟨f, member⟩)

include replay selected in
theorem scalar (event : K → Prop) (bound : ℕ)
    (count : (Finset.univ.filter event).card ≤ bound) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel 1 phase other).elim False (fun v => event (v 0))} ≤
        (bound : ENNReal) / LiftWhirAndGkr.goldExt6Size := by
  rw [eventual_uniform step replay world phase selected,
    SampleableType.prEvent_uniformSample, Fintype.card_fun, Fintype.card_fin, pow_one, card]
  apply ENNReal.div_le_div_right
  exact_mod_cast (WhirGoldFour.singleton_count event).trans count

end
end FormalProof4FHE.HasteBoots.HayateGoldSix
