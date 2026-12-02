module
public import FormalProof4FHE.HasteBoots.PackedPBSNativeFactoryOutputBound
public import FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
@[expose] public section

/-! Stage-rate calibration for the actual retained Gold PBS allocations.
Worker callbacks stay arbitrary; public dimensions, query counts, decoder
radii and numerical error expressions come from the constructed role bundle. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPBSRates
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeFields (Goldilocks goldilocksModulus)
open ConstructedGoldSourceDescriptor (Configuration heights)
open NativeRootMessage (Digest)
open scoped BigOperators
noncomputable section
namespace A
abbrev zero := GoldPBSArithmeticCalibration.zero
abbrev ntt := GoldPBSArithmeticCalibration.ntt
abbrev linear := GoldPBSArithmeticCalibration.linear
abbrev lookup := GoldPBSArithmeticCalibration.lookup
end A

abbrev source (bundle : Bundle) := ConstructedGoldBlindSourceParameters.source bundle
  (NativeBrakedownCalibration.radius .goldilocks .source)
abbrev helper (bundle : Bundle) := ConstructedGoldBlindLookupGeometry.helper bundle
  (NativeBrakedownCalibration.radius .goldilocks .helper)
abbrev finalSource (bundle : Bundle) := ConstructedGoldKeySwitchRouting.descriptor bundle
  (NativeBrakedownCalibration.radius .goldilocks .finalSource)
abbrev finalHelper (bundle : Bundle) := ConstructedGoldRectangularSource.helper bundle .finalHelper (Or.inr rfl)
  (NativeBrakedownCalibration.radius .goldilocks .finalHelper)
abbrev sourceQueries (bundle : Bundle) := (parameters bundle .coefficients).queries.val
abbrev helperQueries (bundle : Bundle) := (parameters bundle .helper).queries.val
abbrev finalQueries (bundle : Bundle) := (parameters bundle .finalCoefficients).queries.val
abbrev finalHelperQueries (bundle : Bundle) := (parameters bundle .finalHelper).queries.val
abbrev sourcePCS (bundle : Bundle) := GoldPBSArithmeticCalibration.opening .source (sourceQueries bundle)
abbrev helperPCS (bundle : Bundle) := GoldPBSArithmeticCalibration.opening .helper (helperQueries bundle)
abbrev finalPCS (bundle : Bundle) := GoldPBSArithmeticCalibration.opening .finalSource (finalQueries bundle)
abbrev finalHelperPCS (bundle : Bundle) := GoldPBSArithmeticCalibration.opening .finalHelper (finalHelperQueries bundle)

theorem source_arity (bundle : Bundle) : (source bundle).front+(source bundle).suffix = 19 :=
  (ConstructedGoldArithmeticCalibration.source_geometry bundle .coefficients (Or.inl rfl) (NativeBrakedownCalibration.radius .goldilocks .source)).2.2

theorem final_arity (bundle : Bundle) : (finalSource bundle).front+(finalSource bundle).suffix = 9 :=
  (ConstructedGoldArithmeticCalibration.source_geometry bundle .finalCoefficients (Or.inr rfl) (NativeBrakedownCalibration.radius .goldilocks .finalSource)).2.2

theorem final_fits (bundle : Bundle) : 9 ≤ (finalSource bundle).front+(finalSource bundle).suffix :=
  (final_arity bundle).ge

theorem final_helper_fits (bundle : Bundle) : 2+9 ≤ (finalHelper bundle).front+(finalHelper bundle).suffix :=
  (ConstructedGoldArithmeticCalibration.helper_arity bundle .finalHelper (Or.inr rfl) (NativeBrakedownCalibration.radius .goldilocks .finalHelper)).ge

theorem source_degree_pos (bundle : Bundle) : 0 < (source bundle).degree :=
  (ConstructedGoldSourceDescriptor.degree_bounds _ (ClassicalGoldRoleBundle.entry_good bundle 0)).1

theorem final_degree_pos (bundle : Bundle) : 0 < (finalSource bundle).degree :=
  (ConstructedGoldSourceDescriptor.degree_bounds _ (ClassicalGoldRoleBundle.entry_good bundle 2)).1

theorem helper_degree_pos (bundle : Bundle) : 0 < (helper bundle).degree := by
  have degree := (ConstructedGoldArithmeticCalibration.helper_geometry bundle .helper (Or.inl rfl) (NativeBrakedownCalibration.radius .goldilocks .helper)).1
  change (helper bundle).degree = 512 at degree
  omega

theorem final_helper_degree_pos (bundle : Bundle) : 0 < (finalHelper bundle).degree := by
  have degree := (ConstructedGoldArithmeticCalibration.helper_geometry bundle .finalHelper (Or.inr rfl) (NativeBrakedownCalibration.radius .goldilocks .finalHelper)).1
  change (finalHelper bundle).degree = 16 at degree
  omega

theorem zero_coe (arity factors : ℕ) (pcs : NNReal) :
    (A.zero arity factors pcs : ENNReal) =
      (((arity : ENNReal)/goldilocksModulus)^4 + (15/(goldilocksModulus : ENNReal))^4 +
        (arity : ENNReal)*(21/(goldilocksModulus : ENNReal))^4) + (factors : ENNReal)*(pcs : ENNReal) := by
  have alphabet : (goldilocksModulus : NNReal) ≠ 0 := by norm_num [NativeFields.goldilocksModulus]
  simp only [A.zero,GoldPBSArithmeticCalibration.zero,GoldPBSArithmeticCalibration.zeroScalar,GoldPBSArithmeticCalibration.q]
  simp only [ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div alphabet,
    ENNReal.coe_natCast,ENNReal.coe_ofNat]

theorem ntt_coe (rows : ℕ) (pcs : NNReal) :
    (A.ntt rows pcs : ENNReal) =
      (((rows : ENNReal)/goldilocksModulus)^4 + 8*(7/(goldilocksModulus : ENNReal))^4) +
        ((pcs : ENNReal)+(pcs : ENNReal)) := by
  have alphabet : (goldilocksModulus : NNReal) ≠ 0 := by norm_num [NativeFields.goldilocksModulus]
  simp only [A.ntt,GoldPBSArithmeticCalibration.ntt,GoldPBSArithmeticCalibration.nttScalar,GoldPBSArithmeticCalibration.q]
  simp only [ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div alphabet,
    ENNReal.coe_natCast,ENNReal.coe_ofNat]

theorem linear_coe (arity factors : ℕ) (pcs : NNReal) :
    (A.linear arity factors pcs : ENNReal) =
      (arity : ENNReal)*(7/(goldilocksModulus : ENNReal))^4 + (factors : ENNReal)*(pcs : ENNReal) := by
  have alphabet : (goldilocksModulus : NNReal) ≠ 0 := by norm_num [NativeFields.goldilocksModulus]
  simp only [A.linear,GoldPBSArithmeticCalibration.linear,GoldPBSArithmeticCalibration.linearScalar,GoldPBSArithmeticCalibration.q]
  simp only [ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div alphabet,
    ENNReal.coe_natCast,ENNReal.coe_ofNat]

theorem lookup_coe (active size arity sources helpers : ℕ) (s h : NNReal)
    (enough : size+1 < goldilocksModulus^3) :
    (A.lookup active size arity sources helpers s h : ENNReal) =
      TupleLookupPair.error (goldilocksModulus^3) 3 active size +
        (RepeatedLookupPCSAlgebra.error NativeExtensionFields.Goldilocks3 .full arity +
          ((sources : ENNReal)*(s : ENNReal)+(helpers : ENNReal)*(h : ENNReal))) := by
  simp only [A.lookup,GoldPBSArithmeticCalibration.lookup,ENNReal.coe_add,ENNReal.coe_mul,
    ENNReal.coe_natCast]
  rw [GoldPBSArithmeticCalibration.pair_coe _ _ enough,GoldPBSArithmeticCalibration.identity_coe]
  rfl

abbrev blindGeometry (bundle : Bundle) (count jobs : ℕ) :=
  RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0)
    (count := count) (repetitions := jobs) (source bundle) (helper bundle)
    (ConstructedGoldBlindLookupGeometry.fits bundle _ _) (sourceQueries bundle) (helperQueries bundle)
abbrev blindTag (bundle : Bundle) (count jobs : ℕ) :=
  RectangularSourceGeometry.tag (count := count) (repetitions := jobs) (source bundle).tag (helper bundle).tag
abbrev blindSymbols (count jobs : ℕ) := RectangularSourceGeometry.symbolWidth (count := count) (repetitions := jobs) 4 4
abbrev blindDomain (bundle : Bundle) (count jobs : ℕ) :=
  RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0)
    (count := count) (repetitions := jobs) (source bundle) (helper bundle)
abbrev blindRadius (bundle : Bundle) (count jobs : ℕ) :=
  RectangularSourceGeometry.radius (count := count) (repetitions := jobs) (source bundle).radius (helper bundle).radius

abbrev finalGeometry (bundle : Bundle) (count jobs : ℕ) :=
  LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0)
    (count := count) (jobs := jobs) (finalSource bundle) (finalHelper bundle)
    (final_fits bundle) (final_helper_fits bundle) (finalQueries bundle) (finalHelperQueries bundle)
abbrev finalTag (bundle : Bundle) (count jobs : ℕ) :=
  LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0)
    (count := count) (jobs := jobs) (finalSource bundle) (finalHelper bundle)
abbrev finalSymbols (count jobs : ℕ) :=
  LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := count) (jobs := jobs)
abbrev finalDomain (bundle : Bundle) (count jobs : ℕ) :=
  LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0)
    (count := count) (jobs := jobs) (finalSource bundle) (finalHelper bundle)
abbrev finalRadius (bundle : Bundle) (count jobs : ℕ) :=
  LogicalRectangularSourceGeometry.radius (count := count) (jobs := jobs) (finalSource bundle).radius (finalHelper bundle).radius

private theorem sum_roots (count jobs : ℕ)
    (f : PaddedMixedWidthLookupOpeningFamily.Root count jobs → ENNReal) (s h : ENNReal)
    (sources : ∀ i, f (.inl i) = s) (helpers : ∀ i, f (.inr i) = h) :
    ((RectangularStagedOpening.factors (List.finRange count) (List.finRange jobs)).map f).sum =
      (count : ENNReal)*s+(jobs : ENNReal)*h := by
  simp only [RectangularStagedOpening.factors,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  simp_rw [sources,helpers]
  simp only [List.map_const',List.length_finRange,List.sum_replicate,nsmul_eq_mul]
  exact add_comm _ _

theorem blind_pcs_error_eq (bundle : Bundle) (count jobs : ℕ) :
    RectangularStagedSharedLookup.pcsError (d := 3) (padding := 1) (helperPadding := 0)
      (g := blindGeometry bundle count jobs) (heights := heights) (tag := blindTag bundle count jobs)
      (symbolWidth := blindSymbols count jobs) (blindDomain bundle count jobs) (blindRadius bundle count jobs) =
      (count : ENNReal)*(sourcePCS bundle : ENNReal)+(jobs : ENNReal)*(helperPCS bundle : ENNReal) := by
  apply sum_roots
  · intro i
    exact ConstructedGoldArithmeticCalibration.source_rectangular_error_eq bundle .coefficients (Or.inl rfl)
  · intro i
    exact ConstructedGoldArithmeticCalibration.helper_error_eq bundle .helper (Or.inl rfl)

theorem final_pcs_error_eq (bundle : Bundle) (count jobs : ℕ) :
    RectangularStagedSharedLookup.pcsError (d := 3) (padding := 1) (helperPadding := 0)
      (g := finalGeometry bundle count jobs) (heights := heights) (tag := finalTag bundle count jobs)
      (symbolWidth := finalSymbols count jobs) (finalDomain bundle count jobs) (finalRadius bundle count jobs) =
      (count : ENNReal)*(finalPCS bundle : ENNReal)+(jobs : ENNReal)*(finalHelperPCS bundle : ENNReal) := by
  apply sum_roots
  · intro i
    exact ConstructedGoldArithmeticCalibration.source_rectangular_error_eq bundle .finalCoefficients (Or.inr rfl)
  · intro i
    exact ConstructedGoldArithmeticCalibration.helper_error_eq bundle .finalHelper (Or.inr rfl)

theorem packed_length : 2^8*4 = 2^(8+2) := (Nat.pow_add 2 8 2).symm

theorem eight_le_q : 8 ≤ goldilocksModulus := by norm_num [goldilocksModulus]
theorem first_le_q : 15 ≤ goldilocksModulus := by norm_num [goldilocksModulus]
theorem round_le_q : 22 ≤ goldilocksModulus := by norm_num [goldilocksModulus]
theorem nodes : 8 ≤ 15 := by decide

theorem blind_radix : 1 < 256 ∧ 256 < goldilocksModulus ∧ goldilocksModulus-1 < 256^8 := by
  norm_num [goldilocksModulus]
theorem switching_radix : 1 < 2^5 ∧ 2^5 < goldilocksModulus ∧ goldilocksModulus-1 < (2^5)^13 := by
  norm_num [goldilocksModulus]
theorem blind_pair_enough : 512+1 < goldilocksModulus^3 := by norm_num [goldilocksModulus]
theorem final_pair_enough : 64+1 < goldilocksModulus^3 := by norm_num [goldilocksModulus]
theorem blind_active_small : 2^21 < goldilocksModulus := by norm_num [goldilocksModulus]
theorem final_active_small : 2^11 < goldilocksModulus := by norm_num [goldilocksModulus]

def rounds : PackedAccumulatorTrace.Rounds 10 := ⟨728,by decide,by decide⟩
theorem positive_dimension : 0 < 728 := by decide
theorem output_shape : 728 ≤ 2^(8+2) := by decide

theorem blind_degrees (bundle : Bundle) (count jobs : ℕ) :
    ∀ root : PaddedMixedWidthLookupOpeningFamily.Root count jobs,
      (blindGeometry bundle count jobs).m root ≤ Fintype.card (Fin (2^heights (blindTag bundle count jobs root))) := by
  intro root
  cases root with
  | inl i =>
    change (source bundle).degree ≤ Fintype.card (Fin (2^heights (source bundle).tag))
    rw [Fintype.card_fin]
    exact
      (ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
        bundle .coefficients (Or.inl rfl)).1
  | inr i =>
    change (helper bundle).degree ≤ Fintype.card (Fin (2^heights (helper bundle).tag))
    rw [Fintype.card_fin]
    exact
      (ConstructedGoldArithmeticCalibration.helper_radius_admission bundle .helper (Or.inl rfl)).1

theorem blind_distances (bundle : Bundle) (count jobs : ℕ) :
    ∀ root : PaddedMixedWidthLookupOpeningFamily.Root count jobs,
      blindRadius bundle count jobs root < Fintype.card Goldilocks ∧
      3*blindRadius bundle count jobs root <
        Code.minDist (BlockCode.code (blindDomain bundle count jobs root) ((blindGeometry bundle count jobs).m root) (blindSymbols count jobs root) :
          Set (Fin (2^heights (blindTag bundle count jobs root)) → Fin (blindSymbols count jobs root) → Goldilocks)) := by
  intro root
  cases root with
  | inl i =>
    exact ⟨(ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
      bundle .coefficients (Or.inl rfl)).2.1,
      (ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
      bundle .coefficients (Or.inl rfl)).2.2.1⟩
  | inr i =>
    exact (ConstructedGoldArithmeticCalibration.helper_radius_admission bundle .helper (Or.inl rfl)).2

theorem final_degrees (bundle : Bundle) (count jobs : ℕ) :
    ∀ root : PaddedMixedWidthLookupOpeningFamily.Root count jobs,
      (finalGeometry bundle count jobs).m root ≤ Fintype.card (Fin (2^heights (finalTag bundle count jobs root))) := by
  intro root
  cases root with
  | inl i =>
    change (finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (finalSource bundle).tag))
    rw [Fintype.card_fin]
    exact
      (ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
        bundle .finalCoefficients (Or.inr rfl)).1
  | inr i =>
    change (finalHelper bundle).degree ≤ Fintype.card (Fin (2^heights (finalHelper bundle).tag))
    rw [Fintype.card_fin]
    exact
      (ConstructedGoldArithmeticCalibration.helper_radius_admission bundle .finalHelper (Or.inr rfl)).1

theorem final_distances (bundle : Bundle) (count jobs : ℕ) :
    ∀ root : PaddedMixedWidthLookupOpeningFamily.Root count jobs,
      finalRadius bundle count jobs root < Fintype.card Goldilocks ∧
      3*finalRadius bundle count jobs root <
        Code.minDist (BlockCode.code (finalDomain bundle count jobs root) ((finalGeometry bundle count jobs).m root) (finalSymbols count jobs root) :
          Set (Fin (2^heights (finalTag bundle count jobs root)) → Fin (finalSymbols count jobs root) → Goldilocks)) := by
  intro root
  cases root with
  | inl i =>
    exact ⟨(ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
      bundle .finalCoefficients (Or.inr rfl)).2.1,
      (ConstructedGoldArithmeticCalibration.source_radius_admission (K := NativeExtensionFields.Goldilocks3)
      bundle .finalCoefficients (Or.inr rfl)).2.2.1⟩
  | inr i =>
    exact (ConstructedGoldArithmeticCalibration.helper_radius_admission bundle .finalHelper (Or.inr rfl)).2

theorem blind_lookup_rate_eq {Message Memory Input HelperMemory : Type} (bundle : Bundle)
    (raw : RectangularRequestLookup.Parameters Goldilocks NativeExtensionFields.Goldilocks3 Message Memory
      Configuration Input Digest Memory HelperMemory 3 1 2 ((source bundle).front+(source bundle).suffix) 17 8
      (fun _ => 3) (fun _ => 512) (fun _ => 1) .full) :
    RequestLookupPairMiddle.errorBudget (Fintype.card NativeExtensionFields.Goldilocks3)
      (fun _ : Fin 8 => 3) (fun _ => 512) (RadixComparisonParameters.configure (q := goldilocksModulus) (radix := 256) raw).active (fun _ => 1) +
      (MixedWidthSharedLookupPCSAlgebra.error NativeExtensionFields.Goldilocks3 .full (2+((source bundle).front+(source bundle).suffix)) +
       RectangularStagedSharedLookup.pcsError (d := 3) (padding := 1) (helperPadding := 0)
        (g := blindGeometry bundle 17 (∑ _ : Fin 8, (1 : ℕ))) (heights := heights) (tag := blindTag bundle 17 (∑ _ : Fin 8, (1 : ℕ)))
        (symbolWidth := blindSymbols 17 (∑ _ : Fin 8, (1 : ℕ))) (blindDomain bundle 17 (∑ _ : Fin 8, (1 : ℕ))) (blindRadius bundle 17 (∑ _ : Fin 8, (1 : ℕ)))) =
      (A.lookup (2^21) 512 21 17 8 (sourcePCS bundle) (helperPCS bundle) : ENNReal) := by
  change RequestLookupPairMiddle.errorBudget (Fintype.card NativeExtensionFields.Goldilocks3)
    (fun _ : Fin 8 => 3) (fun _ => 512) (fun _ => 2^(2+((source bundle).front+(source bundle).suffix))) (fun _ => 1) + _ = _
  rw [lookup_coe _ _ _ _ _ _ _ blind_pair_enough,blind_pcs_error_eq]
  rw [source_arity]
  rw [NativeExtensionFields.goldilocks_card]
  have paired : RequestLookupPairMiddle.errorBudget (goldilocksModulus^3) (fun _ : Fin 8 => 3)
      (fun _ => 512) (fun _ => 2^21) (fun _ => 1) =
      (GoldPBSArithmeticCalibration.pairScalar (2^21) 512 : ENNReal) :=
    GoldPBSArithmeticCalibration.fixed_pair_budget 8 (2^21) 512 (by decide) blind_pair_enough
  rw [paired,GoldPBSArithmeticCalibration.pair_coe _ _ blind_pair_enough]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

theorem final_lookup_rate_eq (bundle : Bundle) :
    RequestLookupPairMiddle.errorBudget (Fintype.card NativeExtensionFields.Goldilocks3)
      (fun _ : Fin 13 => 3) (fun _ => 64) (fun _ => 2^(2+9)) (fun _ => 1) +
      (MixedWidthSharedLookupPCSAlgebra.error NativeExtensionFields.Goldilocks3 .full (2+9) +
       RectangularStagedSharedLookup.pcsError (d := 3) (padding := 1) (helperPadding := 0)
        (g := finalGeometry bundle 27 (∑ _ : Fin 13, (1 : ℕ))) (heights := heights) (tag := finalTag bundle 27 (∑ _ : Fin 13, (1 : ℕ)))
        (symbolWidth := finalSymbols 27 (∑ _ : Fin 13, (1 : ℕ))) (finalDomain bundle 27 (∑ _ : Fin 13, (1 : ℕ))) (finalRadius bundle 27 (∑ _ : Fin 13, (1 : ℕ)))) =
      (A.lookup (2^11) 64 11 27 13 (finalPCS bundle) (finalHelperPCS bundle) : ENNReal) := by
  change RequestLookupPairMiddle.errorBudget (Fintype.card NativeExtensionFields.Goldilocks3)
    (fun _ : Fin 13 => 3) (fun _ => 64) (fun _ => 2^(2+9)) (fun _ => 1) + _ = _
  rw [lookup_coe _ _ _ _ _ _ _ final_pair_enough,final_pcs_error_eq]
  rw [NativeExtensionFields.goldilocks_card]
  have paired : RequestLookupPairMiddle.errorBudget (goldilocksModulus^3) (fun _ : Fin 13 => 3)
      (fun _ => 64) (fun _ => 2^11) (fun _ => 1) =
      (GoldPBSArithmeticCalibration.pairScalar (2^11) 64 : ENNReal) :=
    GoldPBSArithmeticCalibration.fixed_pair_budget 13 (2^11) 64 (by decide) final_pair_enough
  rw [paired,GoldPBSArithmeticCalibration.pair_coe _ _ final_pair_enough]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

variable {K Input Response Memory CommitMemory : Type} [Field K] [DecidableEq K] [Algebra Goldilocks K]

theorem source_opening_le (bundle : Bundle) :
    JointMatrixOpening.error (K := K) (m := (source bundle).degree) (b := 4)
      (queries := sourceQueries bundle) (source bundle).domain (source bundle).radius ≤
      (sourcePCS bundle : ENNReal) :=
  ConstructedGoldArithmeticCalibration.source_error_le (K := K) bundle .coefficients (Or.inl rfl)

theorem source_linear_rate_le (bundle : Bundle) (arity factors : ℕ) :
    (arity : ENNReal)*(7/(goldilocksModulus : ENNReal))^4 + (factors : ENNReal)*
      JointMatrixOpening.error (K := K) (m := (source bundle).degree) (b := 4)
        (queries := sourceQueries bundle) (source bundle).domain (source bundle).radius ≤
      (A.linear arity factors (sourcePCS bundle) : ENNReal) := by
  rw [linear_coe]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (source_opening_le (K := K) bundle))

theorem source_zero_rate_le (bundle : Bundle) (arity factors : ℕ) :
    (((arity : ENNReal)/goldilocksModulus)^4 + (15/(goldilocksModulus : ENNReal))^4 +
      (arity : ENNReal)*(21/(goldilocksModulus : ENNReal))^4) + (factors : ENNReal)*
      JointMatrixOpening.error (K := K) (m := (source bundle).degree) (b := 4)
        (queries := sourceQueries bundle) (source bundle).domain (source bundle).radius ≤
      (A.zero arity factors (sourcePCS bundle) : ENNReal) := by
  rw [zero_coe]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (source_opening_le (K := K) bundle))

theorem source_ntt_rate_le (bundle : Bundle) (rows : ℕ) :
    (((rows : ENNReal)/goldilocksModulus)^4 + 8*(7/(goldilocksModulus : ENNReal))^4) +
      (JointMatrixOpening.error (K := K) (m := (source bundle).degree) (b := 4)
        (queries := sourceQueries bundle) (source bundle).domain (source bundle).radius +
       JointMatrixOpening.error (K := K) (m := (source bundle).degree) (b := 4)
        (queries := sourceQueries bundle) (source bundle).domain (source bundle).radius) ≤
      (A.ntt rows (sourcePCS bundle) : ENNReal) := by
  rw [ntt_coe]
  exact add_le_add le_rfl (add_le_add (source_opening_le (K := K) bundle) (source_opening_le (K := K) bundle))

theorem final_opening_le (bundle : Bundle) :
    JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree) (b := 4)
      (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius ≤
      (finalPCS bundle : ENNReal) :=
  ConstructedGoldArithmeticCalibration.source_error_le (K := K) bundle .finalCoefficients (Or.inr rfl)

theorem final_linear_rate_le (bundle : Bundle) (arity factors : ℕ) :
    (arity : ENNReal)*(7/(goldilocksModulus : ENNReal))^4 + (factors : ENNReal)*
      JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree) (b := 4)
        (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius ≤
      (A.linear arity factors (finalPCS bundle) : ENNReal) := by
  rw [linear_coe]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (final_opening_le (K := K) bundle))

theorem final_zero_rate_le (bundle : Bundle) (arity factors : ℕ) :
    (((arity : ENNReal)/goldilocksModulus)^4 + (15/(goldilocksModulus : ENNReal))^4 +
      (arity : ENNReal)*(21/(goldilocksModulus : ENNReal))^4) + (factors : ENNReal)*
      JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree) (b := 4)
        (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius ≤
      (A.zero arity factors (finalPCS bundle) : ENNReal) := by
  rw [zero_coe]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (final_opening_le (K := K) bundle))

theorem final_ntt_rate_le (bundle : Bundle) (rows : ℕ) :
    (((rows : ENNReal)/goldilocksModulus)^4 + 8*(7/(goldilocksModulus : ENNReal))^4) +
      (JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree) (b := 4)
        (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius +
       JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree) (b := 4)
        (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius) ≤
      (A.ntt rows (finalPCS bundle) : ENNReal) := by
  rw [ntt_coe]
  exact add_le_add le_rfl (add_le_add (final_opening_le (K := K) bundle) (final_opening_le (K := K) bundle))

theorem ntt_rate_le (bundle : Bundle) (enc : MerkleOracle.Encoding Input Digest (List Goldilocks))
    (raw : AuthenticatedNTT.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
      4 8 11 4 (source bundle).front (source bundle).suffix (source bundle).degree (sourceQueries bundle)
      (heights (source bundle).tag)) :
    HadamardNTTProbability.rate (K := K) (AmbientSourceGeometry.ntt (source bundle) enc raw) (source bundle).radius ≤
      (A.ntt 11 (sourcePCS bundle) : ENNReal) := by
  rw [HadamardNTTProbability.rate,ntt_coe,NativeFields.goldilocks_card]
  apply add_le_add le_rfl
  exact add_le_add
    (ConstructedGoldArithmeticCalibration.source_error_le (K := K) bundle .coefficients (Or.inl rfl))
    (ConstructedGoldArithmeticCalibration.source_error_le (K := K) bundle .coefficients (Or.inl rfl))

theorem hadamard_rate_le (bundle : Bundle) (enc : MerkleOracle.Encoding Input Digest (List Goldilocks))
    {FirstMessage Message : Type}
    (raw : AuthenticatedZeroCheck.Scheme Goldilocks (PBSHadamard.Factor 16) (PBSHadamard.Term 16)
      FirstMessage Message Input Digest Configuration Response Memory CommitMemory 4 18
      (source bundle).front (source bundle).suffix (source bundle).degree (sourceQueries bundle)
      (heights (source bundle).tag)) :
    PackedPBSHadamardNTTJointBound.rate (K := K) (AmbientSourceGeometry.zero (source bundle) enc raw) (source bundle).radius ≤
      (A.zero 18 33 (sourcePCS bundle) : ENNReal) := by
  rw [PackedPBSHadamardNTTJointBound.rate,zero_coe,NativeFields.goldilocks_card]
  apply add_le_add le_rfl
  exact mul_le_mul' le_rfl
    (ConstructedGoldArithmeticCalibration.source_error_le (K := K) bundle .coefficients (Or.inl rfl))


/-- Extraction always borrows the retained final coefficient decoder, so its
supremum over adaptive private memory has the same calibrated finite rate. -/
theorem extraction_rate_le (bundle : Bundle)
    (raw : Memory → KeySwitchPaddedExtraction.Scheme (q := goldilocksModulus) (c := 8) (lanes := 2)
      (Input := Input) (Cfg := Configuration) (Response := Response) (Memory := Memory)
      (CommitMemory := CommitMemory) (heights := heights))
    (build : (memory : Memory) → ((Unit → Digest) × CommitMemory) →
      PreparedPublicZeroTerminal.Packet Goldilocks Unit Memory 4 8 → (factor : Unit) →
        SingletonOpening.Protocol Goldilocks Input Digest Configuration Response Memory 4
          (finalSource bundle).front (finalSource bundle).suffix (finalSource bundle).degree
          (finalQueries bundle) (heights (finalSource bundle).tag)) :
    ExtractionNativeRate.bound (K := K)
      (KeySwitchSourceFactories.extraction (finalSource bundle)
        ((Nat.add_comm 8 1).le.trans (final_fits bundle)) raw build)
      (fun _ _ => (finalSource bundle).radius) ≤ (A.zero 8 1 (finalPCS bundle) : ENNReal) := by
  apply iSup_le
  intro memory
  rw [ExtractionNativeRate.rate,ExtractionNativeRate.arithmetic,NativeFields.goldilocks_card]
  change (((8 : ENNReal)/goldilocksModulus)^4+(15/(goldilocksModulus : ENNReal))^4+
    8*(21/(goldilocksModulus : ENNReal))^4) +
    (([()]).map (fun _ => JointMatrixOpening.error (K := K) (m := (finalSource bundle).degree)
      (b := 4) (queries := finalQueries bundle) (finalSource bundle).domain (finalSource bundle).radius)).sum ≤ _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simpa only [Nat.cast_one,Nat.cast_ofNat,one_mul] using final_zero_rate_le (K := K) bundle 8 1

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPBSRates
