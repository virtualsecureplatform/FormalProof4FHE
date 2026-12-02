module

import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import FormalProof4FHE.HasteBoots.ModuleCodeProximity
public import FormalProof4FHE.HasteBoots.StructuredOpening

@[expose] public section

/-! Rectangular base-field tests on the actual whole-column block-code layout.
`codeWidth` is the symbol width; `testWidth` is the number of independent
random rows. They need not agree. This is a fixed-word interactive law;
production oracle causality and availability remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.RectangularBaseProximity

open Code ProbabilityTheory

noncomputable section

variable {F Position Row : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Position] [Fintype Row] {codeWidth : ℕ}

def stack (word : Position → Row → Fin codeWidth → F) : WordStack (A := Fin codeWidth → F) Row Position :=
  Matrix.of (fun row position => word position row)

omit [Fintype F] [DecidableEq F] [Fintype Position] in
/-- Every row combination uses precisely the native complete-symbol layout. -/
theorem combination (word : Position → Row → Fin codeWidth → F) (weights : Row → F) :
    Fintype.linearCombination F (Matrix.of.symm (stack word)) weights =
      StructuredOpening.combine weights word := by
  ext position coordinate
  simp only [Fintype.linearCombination_apply,stack,Matrix.of_symm_apply,
    Matrix.of_apply,StructuredOpening.combine,Finset.sum_apply,Pi.smul_apply]

omit [Fintype F] in
/-- The far premise is measured on common columns containing every row and
symbol coordinate, exactly as for the common-source decoder. -/
theorem far_lift (domain : Position ↪ F) (m radius : ℕ)
    (word : Position → Row → Fin codeWidth → F)
    (far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain m codeWidth) source ∧
      hammingDist word source ≤ radius) :
    radius < Code.distFromCode (⋈|stack word) ((BlockCode.code domain m codeWidth)^⋈Row) := by
  classical
  by_contra notFar
  obtain ⟨source,coded,close⟩ := (Code.closeToCode_iff_closeToCodeword_of_minDist
    (u := (⋈|stack word)) (C := ((BlockCode.code domain m codeWidth)^⋈Row)) (e := radius)).mp
      (not_lt.mp notFar)
  apply far
  refine ⟨fun position row => source position row, ?_, ?_⟩
  · exact (Code.mem_moduleInterleavedCode_iff (F := F) (A := Fin codeWidth → F)
      (κ := Row) (ι := Position) (MC := BlockCode.code domain m codeWidth) (v := source)).mp coded
  · exact close

/-- Independent base-field rows yield a conservative rectangular bound. No
extension-field identification or equality of the two widths is required. -/
theorem matrix_bound (domain : Position ↪ F) (m radius testWidth : ℕ)
    (word : Position → Row → Fin codeWidth → F)
    [SampleableType (Row → F)] [SampleableType (Fin testWidth → Row → F)]
    [SampleableType (Submodule.span F (Set.range (stack word)))]
    [SampleableType (ModuleCodeProximity.toSpan (F := F) (stack word)).toAddMonoidHom.ker]
    (large : radius < Fintype.card F)
    (small : 3*radius < Code.minDist (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)))
    (far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain m codeWidth) source ∧
      hammingDist word source ≤ radius) :
    Pr{let matrix ← $ᵗ (Fin testWidth → Row → F)}[∀ lane,
      Code.distFromCode (StructuredOpening.combine (matrix lane) word)
        (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) ≤ radius] ≤
      ((Code.minDist (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) : ENNReal) /
        Fintype.card F)^testWidth := by
  have bound := ModuleCodeProximity.rectangular_bound (BlockCode.code domain m codeWidth)
    (stack word) radius testWidth large small (far_lift domain m radius word far)
  simpa only [combination] using bound

/-- Explicit RS distance, still with independent test and code-symbol widths. -/
theorem matrix_bound_distance [Nonempty Position] [NeZero codeWidth]
    (domain : Position ↪ F) (m radius testWidth : ℕ) (positive : 0 < m)
    (word : Position → Row → Fin codeWidth → F)
    [SampleableType (Row → F)] [SampleableType (Fin testWidth → Row → F)]
    [SampleableType (Submodule.span F (Set.range (stack word)))]
    [SampleableType (ModuleCodeProximity.toSpan (F := F) (stack word)).toAddMonoidHom.ker]
    (large : radius < Fintype.card F)
    (small : 3*radius < Fintype.card Position - m + 1)
    (far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain m codeWidth) source ∧
      hammingDist word source ≤ radius) :
    Pr{let matrix ← $ᵗ (Fin testWidth → Row → F)}[∀ lane,
      Code.distFromCode (StructuredOpening.combine (matrix lane) word)
        (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) ≤ radius] ≤
      (((Fintype.card Position - m + 1 : ℕ) : ENNReal) / Fintype.card F)^testWidth := by
  have smallCode : 3*radius < Code.minDist
      (BlockCode.code domain m codeWidth : Set (Position → Fin codeWidth → F)) := by
    rwa [BlockCode.minDist domain m codeWidth positive]
  simpa only [BlockCode.minDist domain m codeWidth positive] using
    matrix_bound domain m radius testWidth word large smallCode far

/-- Coefficients whose row combination is a codeword on the fixed positions. -/
def consistentWeights (code : Submodule F (Position → Fin codeWidth → F))
    (word : Position → Row → Fin codeWidth → F) : Submodule F (Row → F) :=
  code.comap (Fintype.linearCombination F (Matrix.of.symm (stack word)))

omit [DecidableEq F] [Fintype Position] in
theorem uniform_lanes_mem_subspace (good : Submodule F (Row → F)) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∀ lane, matrix lane ∈ good] =
      ((1 : ENNReal) / Fintype.card F)^((Fintype.card Row - Module.finrank F good) * width) := by
  classical
  rw [ModuleCodeProximity.uniform_repetition, SampleableType.prEvent_uniformSample, ← Fintype.card_subtype]
  rw [Module.card_eq_pow_finrank (K := F) (V := good), Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, pow_mul]
  congr 1
  have dim : Module.finrank F good ≤ Fintype.card Row := by simpa using good.finrank_le
  have pos : (0 : NNReal) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have ratio : ((Fintype.card F : NNReal)^Module.finrank F good) / (Fintype.card F : NNReal)^Fintype.card Row =
      (1 / (Fintype.card F : NNReal))^(Fintype.card Row - Module.finrank F good) := by
    rw [div_pow, one_pow, div_eq_div_iff (pow_ne_zero _ pos.ne') (pow_ne_zero _ pos.ne'),
      ← pow_add, Nat.add_sub_of_le dim, one_mul]
  simpa only [ENNReal.coe_div (pow_ne_zero _ pos.ne'), ENNReal.coe_pow, ENNReal.coe_natCast,
    ENNReal.coe_div pos.ne', ENNReal.coe_one] using congrArg (fun x : NNReal => (x : ENNReal)) ratio

omit [DecidableEq F] [Fintype Position] in
/-- Exact probability for a fixed column set, including sets with multiple
independent linear constraints on the random row coefficients. -/
theorem consistent_matrix_probability (code : Submodule F (Position → Fin codeWidth → F))
    (word : Position → Row → Fin codeWidth → F) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∀ lane,
      StructuredOpening.combine (matrix lane) word ∈ code] =
      ((1 : ENNReal) / Fintype.card F)^
        ((Fintype.card Row - Module.finrank F (consistentWeights code word)) * width) := by
  classical
  let good := consistentWeights code word
  have eventEq (v : Row → F) : StructuredOpening.combine v word ∈ code ↔ v ∈ good := by
    change _ ↔ Fintype.linearCombination F (Matrix.of.symm (stack word)) v ∈ code
    rw [combination]
  simp_rw [eventEq]
  exact uniform_lanes_mem_subspace good width

omit [DecidableEq F] [Fintype Position] in
theorem inconsistent_matrix_probability_le (code : Submodule F (Position → Fin codeWidth → F))
    (word : Position → Row → Fin codeWidth → F) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)]
    (inconsistent : ¬CommonSource.RowsIn code word) :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∀ lane,
      StructuredOpening.combine (matrix lane) word ∈ code] ≤
      ((1 : ENNReal) / Fintype.card F)^width := by
  classical
  have proper : consistentWeights code word ≠ ⊤ := by
    intro full
    apply inconsistent
    intro row
    let v : Row → F := fun i => if i = row then 1 else 0
    have inside : v ∈ consistentWeights code word := full ▸ Submodule.mem_top
    change Fintype.linearCombination F (Matrix.of.symm (stack word)) v ∈ code at inside
    rw [combination] at inside
    have rowEq : StructuredOpening.combine v word = fun pos => word pos row := by
      funext pos
      simp [StructuredOpening.combine, v, ite_smul]
    exact rowEq ▸ inside
  have dim : Module.finrank F (consistentWeights code word) < Fintype.card Row := by
    simpa using Submodule.finrank_lt proper
  rw [consistent_matrix_probability]
  apply pow_le_pow_right_of_le_one'
  · exact ENNReal.div_le_of_le_mul (by simp [Nat.one_le_iff_ne_zero, Fintype.card_ne_zero])
  · simpa using Nat.mul_le_mul_right width (show 1 ≤ Fintype.card Row - Module.finrank F (consistentWeights code word) by omega)

omit [DecidableEq F] [Fintype Position] in
/-- The response may select any member of a fixed family after seeing the
matrix. Each candidate contributes its own codimension to the union bound. -/
theorem consistent_matrix_family_le {I : Type} (family : Finset I)
    (code : I → Submodule F (Position → Fin codeWidth → F))
    (word : I → Position → Row → Fin codeWidth → F) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i ∈ family, ∀ lane,
      StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ∑ i ∈ family, ((1 : ENNReal) / Fintype.card F)^
        ((Fintype.card Row - Module.finrank F (consistentWeights (code i) (word i))) * width) := by
  apply (prEvent_exists_finset_le family ($ᵗ (Fin width → Row → F) : ProbComp _) (fun i matrix => ∀ lane : Fin width,
    StructuredOpening.combine (matrix lane) (word i) ∈ code i)).trans
  exact Finset.sum_le_sum fun i _ => (consistent_matrix_probability (code i) (word i) width).le

/-- Only distinct inclusion-maximal weight spaces can enlarge the union of
events, even when a response selects its column set after the matrix draw. -/
noncomputable def maximalWeightSpaces {I : Type} (family : Finset I)
    (spaces : I → Submodule F (Row → F)) : Finset (Submodule F (Row → F)) := by
  classical
  let image := family.image spaces
  exact image.filter (Maximal (· ∈ image))

omit [DecidableEq F] [Fintype Position] in
theorem consistent_matrix_maximal_spaces_le {I : Type} (family : Finset I)
    (code : I → Submodule F (Position → Fin codeWidth → F))
    (word : I → Position → Row → Fin codeWidth → F) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i ∈ family, ∀ lane,
      StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ∑ space ∈ maximalWeightSpaces family (fun i => consistentWeights (code i) (word i)),
        ((1 : ENNReal) / Fintype.card F)^((Fintype.card Row - Module.finrank F space) * width) := by
  classical
  let spaces := fun i => consistentWeights (code i) (word i)
  let maximal := maximalWeightSpaces family spaces
  let draw := ($ᵗ (Fin width → Row → F) : ProbComp _)
  apply (prEvent_mono draw _ (fun matrix => ∃ space ∈ maximal, ∀ lane, matrix lane ∈ space) ?_).trans
  · apply (prEvent_exists_finset_le maximal draw (fun space matrix => ∀ lane, matrix lane ∈ space)).trans
    exact Finset.sum_le_sum fun space _ => (uniform_lanes_mem_subspace space width).le
  · rintro matrix ⟨i, hi, fits⟩
    obtain ⟨space, contains, top⟩ := (family.image spaces).exists_le_maximal (Finset.mem_image_of_mem spaces hi)
    refine ⟨space, Finset.mem_filter.mpr ⟨top.1, top⟩, fun lane => contains ?_⟩
    change Fintype.linearCombination F (Matrix.of.symm (stack (word i))) (matrix lane) ∈ code i
    rw [combination]
    exact fits lane

omit [DecidableEq F] [Fintype Position] in
/-- When every restriction shares one hyperplane of consistent row weights,
all inconsistent restrictions together incur only a single field-test charge. -/
theorem common_hyperplane_probability_le {I : Type} (code : I → Submodule F (Position → Fin codeWidth → F))
    (word : I → Position → Row → Fin codeWidth → F) (width : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)]
    (plane : Submodule F (Row → F)) (dimension : Module.finrank F plane + 1 = Fintype.card Row)
    (shared : ∀ i, plane ≤ consistentWeights (code i) (word i)) :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i, consistentWeights (code i) (word i) ≠ ⊤ ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ((1 : ENNReal) / Fintype.card F)^width := by
  apply (prEvent_mono ($ᵗ (Fin width → Row → F) : ProbComp _) _ (fun matrix => ∀ lane, matrix lane ∈ plane) ?_).trans
  · rw [uniform_lanes_mem_subspace, show Fintype.card Row - Module.finrank F plane = 1 by omega, one_mul]
  · rintro matrix ⟨i, proper, fitted⟩ lane
    have smaller : Module.finrank F (consistentWeights (code i) (word i)) < Fintype.card Row := by
      simpa using Submodule.finrank_lt proper
    have same : plane = consistentWeights (code i) (word i) := by
      by_contra ne
      have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (shared i) ne)
      omega
    rw [same]
    change Fintype.linearCombination F (Matrix.of.symm (stack (word i))) (matrix lane) ∈ code i
    rw [combination]
    exact fitted lane

omit [DecidableEq F] [Fintype Position] in
/-- A shared subspace of codimension r leaves at most 1+p+...+p^(r-1)
hyperplanes to test across all proper restrictions of the fixed word. -/
theorem shared_subspace_probability_le {I : Type} (code : I → Submodule F (Position → Fin codeWidth → F))
    (word : I → Position → Row → Fin codeWidth → F) (width rank : ℕ)
    [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)]
    (common : Submodule F (Row → F)) (dimension : Module.finrank F common + rank = Fintype.card Row)
    (shared : ∀ i, common ≤ consistentWeights (code i) (word i)) :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i, consistentWeights (code i) (word i) ≠ ⊤ ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ((∑ j ∈ Finset.range rank, Fintype.card F ^ j : ℕ) : ENNReal) *
        ((1 : ENNReal) / Fintype.card F)^width := by
  classical
  let Lines := Projectivization F common.dualAnnihilator
  let : Finite (Module.Dual F (Row → F)) := Finite.of_injective (fun f => (f : (Row → F) → F)) DFunLike.coe_injective
  let : Fintype Lines := Fintype.ofFinite (Projectivization F common.dualAnnihilator)
  have dim : Module.finrank F common.dualAnnihilator = rank := by
    have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq common
    rw [Module.finrank_fintype_fun_eq_card] at sum
    omega
  have count : Fintype.card Lines = ∑ j ∈ Finset.range rank, Fintype.card F ^ j := by
    simpa only [Nat.card_eq_fintype_card] using Projectivization.card_of_finrank F common.dualAnnihilator dim
  let covers := fun (line : Lines) (matrix : Fin width → Row → F) =>
    ∀ lane, matrix lane ∈ LinearMap.ker line.rep.val
  let draw := ($ᵗ (Fin width → Row → F) : ProbComp _)
  apply (prEvent_mono draw _ (fun matrix => ∃ line : Lines, covers line matrix) ?_).trans
  · rw [← count]
    apply prEvent_exists_le_card_mul draw covers
    intro line
    have nonzero : line.rep.val ≠ 0 := fun h => line.rep_nonzero (Subtype.ext h)
    have one := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
    rw [Module.finrank_fintype_fun_eq_card] at one
    change Pr{let mat ← $ᵗ (Fin width → Row → F)}[∀ lane, mat lane ∈ LinearMap.ker line.rep.val] ≤ _
    rw [uniform_lanes_mem_subspace, show Fintype.card Row - Module.finrank F (LinearMap.ker line.rep.val) = 1 by omega, one_mul]
  · rintro matrix ⟨i, proper, fits⟩
    obtain ⟨form, nz, contains⟩ := (consistentWeights (code i) (word i)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
    let f : common.dualAnnihilator := ⟨form, (common.mem_dualAnnihilator form).mpr
      (fun x hx => contains (shared i hx))⟩
    have nz' : f ≠ 0 := fun h => nz (congrArg Subtype.val h)
    refine ⟨Projectivization.mk F f nz', fun lane => ?_⟩
    obtain ⟨a, eq⟩ := Projectivization.exists_smul_eq_mk_rep F f nz'
    have inside : matrix lane ∈ consistentWeights (code i) (word i) := by
      change Fintype.linearCombination F (Matrix.of.symm (stack (word i))) (matrix lane) ∈ code i
      rw [combination]
      exact fits lane
    have vanishes : f.val (matrix lane) = 0 := contains inside
    change ((Projectivization.mk F f nz').rep.val) (matrix lane) = 0
    rw [← eq]
    change (a : F) • f.val (matrix lane) = 0
    rw [vanishes, smul_zero]

omit [DecidableEq F] [Fintype Position] in
/-- Several row error patterns induce a common kernel. Only the rank of
their amplitude map enters the field-test loss. -/
theorem low_rank_error_family_le {I : Type} (code : I → Submodule F (Position → Fin codeWidth → F))
    (word source : I → Position → Row → Fin codeWidth → F) (patterns : ℕ)
    (errorWord : I → Fin patterns → Position → Fin codeWidth → F)
    (amplitude : Fin patterns → Row → F) (coded : ∀ i, CommonSource.RowsIn (code i) (source i))
    (decomposition : ∀ i p r, word i p r = source i p r + ∑ j, amplitude j r • errorWord i j p)
    (width : ℕ) [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    let coefficients := LinearMap.pi (fun j => Fintype.linearCombination F (amplitude j))
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i, consistentWeights (code i) (word i) ≠ ⊤ ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ((∑ j ∈ Finset.range (Module.finrank F (LinearMap.range coefficients)), Fintype.card F ^ j : ℕ) : ENNReal) *
        ((1 : ENNReal) / Fintype.card F)^width := by
  classical
  intro coefficients
  apply shared_subspace_probability_le code word width _ coefficients.ker
    (by simpa only [add_comm, Module.finrank_fintype_fun_eq_card] using coefficients.finrank_range_add_finrank_ker)
  intro i weights member
  have zero : ∀ j, ∑ row, weights row * amplitude j row = 0 := by
    intro j
    simpa [coefficients, LinearMap.pi_apply, Fintype.linearCombination_apply, smul_eq_mul] using
      congrFun (LinearMap.mem_ker.mp member) j
  change Fintype.linearCombination F (Matrix.of.symm (stack (word i))) weights ∈ code i
  rw [combination]
  have equal : StructuredOpening.combine weights (word i) = StructuredOpening.combine weights (source i) := by
    funext p
    simp only [StructuredOpening.combine, decomposition, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r j => (weights r * amplitude j r) • errorWord i j p)]
    simp only [← Finset.sum_smul, zero, zero_smul, Finset.sum_const_zero, add_zero]
  exact equal ▸ StructuredOpening.combine_mem (code i) weights (source i) (coded i)

omit [DecidableEq F] [Fintype Position] in
/-- A shared rank-one row error has one weight hyperplane for all restrictions,
regardless of the support or the number of candidate column sets. -/
theorem rank_one_error_family_le {I : Type} (code : I → Submodule F (Position → Fin codeWidth → F))
    (word source : I → Position → Row → Fin codeWidth → F) (errorWord : I → Position → Fin codeWidth → F)
    (amplitude : Row → F) (nonzero : ∃ row, amplitude row ≠ 0)
    (coded : ∀ i, CommonSource.RowsIn (code i) (source i))
    (decomposition : ∀ i p r, word i p r = source i p r + amplitude r • errorWord i p)
    (width : ℕ) [SampleableType (Row → F)] [SampleableType (Fin width → Row → F)] :
    Pr{let matrix ← $ᵗ (Fin width → Row → F)}[∃ i, consistentWeights (code i) (word i) ≠ ⊤ ∧
      ∀ lane, StructuredOpening.combine (matrix lane) (word i) ∈ code i] ≤
      ((1 : ENNReal) / Fintype.card F)^width := by
  classical
  let form := Fintype.linearCombination F amplitude
  have nz : form ≠ 0 := by
    obtain ⟨row, diff⟩ := nonzero
    intro zero
    have test := LinearMap.congr_fun zero (Pi.single row (1 : F))
    simp [form, Fintype.linearCombination_apply_single, diff] at test
  apply common_hyperplane_probability_le code word width form.ker
    (by simpa using Module.Dual.finrank_ker_add_one_of_ne_zero nz)
  intro i weights member
  have vanishes : (∑ r, weights r * amplitude r) = 0 := by
    simpa [form, Fintype.linearCombination_apply, smul_eq_mul] using (LinearMap.mem_ker.mp member)
  change Fintype.linearCombination F (Matrix.of.symm (stack (word i))) weights ∈ code i
  rw [combination]
  have equal : StructuredOpening.combine weights (word i) = StructuredOpening.combine weights (source i) := by
    funext p
    simp only [StructuredOpening.combine, decomposition, smul_add, smul_smul, Finset.sum_add_distrib,
      ← Finset.sum_smul, vanishes, zero_smul, add_zero]
  exact equal ▸ StructuredOpening.combine_mem (code i) weights (source i) (coded i)

/-- On a fixed set of exactly one more column than the message dimension,
an inconsistent snapshot can project to codewords in every lane only rarely. -/
theorem inconsistent_test_columns [Nonempty Position] [NeZero codeWidth]
    (domain : Position ↪ F) (m testWidth : ℕ) (positive : 0 < m)
    (size : Fintype.card Position = m + 1) (word : Position → Row → Fin codeWidth → F)
    [SampleableType (Row → F)] [SampleableType (Fin testWidth → Row → F)]
    [SampleableType (Submodule.span F (Set.range (stack word)))]
    [SampleableType (ModuleCodeProximity.toSpan (F := F) (stack word)).toAddMonoidHom.ker]
    (inconsistent : ¬CommonSource.RowsIn (BlockCode.code domain m codeWidth) word) :
    Pr{let matrix ← $ᵗ (Fin testWidth → Row → F)}[∀ lane,
      StructuredOpening.combine (matrix lane) word ∈ BlockCode.code domain m codeWidth] ≤
      ((2 : ENNReal) / Fintype.card F)^testWidth := by
  have far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain m codeWidth) source ∧
      hammingDist word source ≤ 0 := by
    rintro ⟨source, coded, close⟩
    exact inconsistent ((hammingDist_eq_zero.mp (Nat.le_zero.mp close)) ▸ coded)
  have estimate := matrix_bound_distance domain m 0 testWidth positive word
    Fintype.card_pos (by omega) far
  simpa [size, Code.distFromCode_eq_zero_iff_mem] using estimate

end
end FormalProof4FHE.HasteBoots.RectangularBaseProximity
