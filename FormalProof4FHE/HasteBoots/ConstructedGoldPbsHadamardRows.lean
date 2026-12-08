module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttWork
public import FormalProof4FHE.HasteBoots.PBSHadamardBlindRotation
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardRows
open ConstructedGoldPbsBlindSplit
open NativeFields (Goldilocks)
open PBSHadamardBlindRotation (digitEquiv)
open scoped BigOperators
noncomputable section

/-- The verifier interleaves sixteen digit/key pairs before the result factor. -/
def factor (source : Tables) (i : Fin 33) : ℕ → Fin 4 → Goldilocks :=
  if h : i.val < 32 then
    let entry := (digitEquiv 8).symm ⟨i.val / 2,by omega⟩
    if i.val % 2 = 0 then source.digitImage entry.1 entry.2 else source.key entry.1 entry.2
  else source.result

/-- A false external product makes the native 33-factor expression nonzero
at a Boolean cell and lane of the committed main table. -/
theorem wrong_cell (source : Tables) (wrong : WrongProduct source) :
    ∃ (cell : Fin (2^19)) (lane : Fin 4),
      (∑ i : Fin 16, factor source ⟨2*i.val,by have := i.isLt; omega⟩ cell.val lane *
        factor source ⟨2*i.val+1,by have := i.isLt; omega⟩ cell.val lane) -
        factor source 32 cell.val lane ≠ 0 := by
  obtain ⟨round,half,bad⟩ := wrong
  by_contra! all
  apply bad
  funext k
  let pos := (round.val+2^10*(if half then 1 else 0))*2^10+k.val
  have bound : pos / 4 < 2^19 := by
    have hr := round.isLt
    have hk := k.isLt
    dsimp [pos]
    split <;> omega
  let cell : Fin (2^19) := ⟨pos/4,bound⟩
  let lane : Fin 4 := ⟨pos%4,Nat.mod_lt _ (by decide)⟩
  have eq := (sub_eq_zero.mp (all cell lane)).symm
  rw [←(digitEquiv 8).sum_comp] at eq
  simp only [Fintype.sum_prod_type] at eq
  simp only [Finset.sum_apply,Pi.mul_apply]
  change source.result cell.val lane = _
  refine eq.trans ?_
  apply Finset.sum_congr rfl
  intro side _
  apply Finset.sum_congr rfl
  intro level _
  let i := digitEquiv 8 (side,level)
  have hi : i.val < 16 := i.isLt
  have even : 2*i.val < 32 := by omega
  have odd : 2*i.val+1 < 32 := by omega
  change factor source ⟨2*i.val,_⟩ cell.val lane * factor source ⟨2*i.val+1,_⟩ cell.val lane =
    source.digitImage side level cell.val lane * source.key side level cell.val lane
  have a : (⟨2*i.val/2,by omega⟩ : Fin (2*8)) = i := Fin.ext (by change 2*i.val/2 = i.val; omega)
  have b : (⟨(2*i.val+1)/2,by omega⟩ : Fin (2*8)) = i := Fin.ext (by change (2*i.val+1)/2 = i.val; omega)
  simp only [factor,dite_eq_left even,dite_eq_left odd,a,b,show 2*i.val%2 = 0 by omega,
    show (2*i.val+1)%2 = 1 by omega,ite_true,one_ne_zero,ite_false,i,Equiv.symm_apply_apply]

/-- Every factor in the algebraic expression reads the root selected by the
native source constructor, including the last evaluation in slot 32. -/
theorem factor_source {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (runtime : NativeGoldPbsHadamardContext.Runtime) (built : NativeGoldPbsHadamardContext.Built)
    (computed : NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input ctx.bundle 8 ctx.repetitions
      ctx.proof.payload.sources.evaluations ctx.binary.roots) runtime = some built)
    (dummy : NativeRootMessage.Digest) (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation)
    (i : Fin 33) : ∃ src, built.context.sources.val[i.val]? = some src ∧
      src.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      factor (tables dummy world history ctx) i = table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
  have ds := ConstructedGoldPbsHadamardContext.digits_eight _ _ _ _ _ _ computed
  have spec := NativeGoldPbsHadamardContext.construct_spec _ _ _ computed
  have count : built.pairs = 16 := Fin.ext (by change built.pairs.val = 16; omega)
  have made := spec.2.2.2.1
  rw [count] at made
  have lim := i.isLt
  by_cases h : i.val < 32
  · let j : Fin 16 := ⟨i.val/2,by omega⟩
    let entry := (digitEquiv 8).symm j
    have slotAt : slot entry.1 entry.2 = j.val := congrArg Fin.val ((digitEquiv 8).apply_symm_apply j)
    by_cases even : i.val % 2 = 0
    · obtain ⟨src,atSrc,pars,root⟩ := NativeGoldPbsHadamardSources.evaluation_getter _ _ _ _ _ _ made j.castSucc
      rw [show 2*j.castSucc.val = i.val by change 2*(i.val/2) = i.val; omega] at atSrc
      refine ⟨src,atSrc,pars,?_⟩
      change ctx.proof.payload.sources.evaluations.val[j.val]? = some src.root at root
      simp only [factor,dite_eq_left h,ite_eq_left even]
      change rootTable _ _ _ _ _ (slot entry.1 entry.2) = _
      rw [slotAt,rootTable,List.getD_eq_getElem?_getD,root,Option.getD_some]
    · obtain ⟨src,atSrc,pars,root⟩ := NativeGoldPbsHadamardSources.key_getter _ _ _ _ _ _ made j
      rw [show 2*j.val+1 = i.val by change 2*(i.val/2)+1 = i.val; omega] at atSrc
      refine ⟨src,atSrc,pars,?_⟩
      change ctx.binary.roots.val[j.val]? = some src.root at root
      simp only [factor,dite_eq_left h,ite_eq_right even]
      change rootTable _ _ _ _ _ (slot entry.1 entry.2) = _
      rw [slotAt,rootTable,List.getD_eq_getElem?_getD,root,Option.getD_some]
  · have last : i.val = 32 := by omega
    obtain ⟨src,atSrc,pars,root⟩ := NativeGoldPbsHadamardSources.evaluation_getter _ _ _ _ _ _ made (16 : Fin 17)
    rw [last]
    refine ⟨src,atSrc,pars,?_⟩
    change ctx.proof.payload.sources.evaluations.val[16]? = some src.root at root
    simp only [factor,dite_eq_right h]
    change rootTable _ _ _ _ _ 16 = _
    rw [rootTable,List.getD_eq_getElem?_getD,root,Option.getD_some]

open ConstructedGoldPbsHadamardContract (goldShape)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)

theorem wrong_expression (source : Tables) (admitted : NativeGoldPackedShape.Admitted goldShape)
    (wrong : WrongProduct source) :
    ∃ (point : MatrixFold.Cube 19) (lane : Fin 4),
      PackedSumcheckRound.expression (arity goldShape) (coefficient goldShape) (factorIndex goldShape admitted)
        (fun i => factor source i ((FlatMatrixFold.index 19) point).val lane) ≠ 0 := by
  obtain ⟨cell,lane,nonzero⟩ := wrong_cell source wrong
  refine ⟨(FlatMatrixFold.index 19).symm cell,lane,?_⟩
  rw [Equiv.apply_symm_apply]
  exact fun zero => nonzero ((ConstructedGoldPbsHadamardContract.gold_expression admitted
    (fun i => factor source i cell.val lane)).symm.trans zero)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardRows
