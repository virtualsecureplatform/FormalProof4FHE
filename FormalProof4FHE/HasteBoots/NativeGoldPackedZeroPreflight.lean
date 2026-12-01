module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
@[expose] public section

/-! Actual ordered packed ZeroCheck batch preflight. The reduced shape adds
the public EQ factor at the original factor count, preserving term and index
order. Unchecked usize allocation/arithmetic failures are explicit `none`.
No caller supplies degrees, reduced shapes or proof-shape certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
open NativeGoldPackedShape (Shape Term validate)
open NativeGoldPackedZeroWire (Statement Proof Instance)
open NativeTranscript (Transcript)

def reductionFits (shape : Shape) : Bool :=
  decide (shape.numFactors.val+1 < 2^64) &&
    shape.terms.val.all (fun term => decide (term.2.val.length+1 < 2^64))

def reducedShape (shape : Shape) : Option Shape :=
  if fits : reductionFits shape = true then
    have bounds : shape.numFactors.val+1 < 2^64 ∧ ∀ term ∈ shape.terms.val, term.2.val.length+1 < 2^64 := by
      simpa only [reductionFits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using fits
    some ⟨⟨shape.numVariables.val-1,(Nat.sub_le _ _).trans_lt shape.numVariables.isLt⟩,shape.width,
      ⟨shape.numFactors.val+1,bounds.1⟩,
      ⟨shape.terms.val.attach.map (fun term =>
        (term.val.1,⟨term.val.2.val ++ [shape.numFactors],by
          simpa only [List.length_append,List.length_singleton] using bounds.2 term.val term.property⟩)),by
        simpa only [List.length_map,List.length_attach] using shape.terms.property⟩⟩
  else none

/-- Literal source order and coefficient spellings survive addition of EQ. -/
theorem reduced_spec (shape reduced : Shape) (accepted : reducedShape shape = some reduced) :
    reduced.numVariables.val = shape.numVariables.val-1 ∧ reduced.width = shape.width ∧
      reduced.numFactors.val = shape.numFactors.val+1 ∧
      reduced.terms.val.map (fun term => (term.1,term.2.val)) =
        shape.terms.val.map (fun term => (term.1,term.2.val ++ [shape.numFactors])) := by
  unfold reducedShape at accepted
  split at accepted
  · have same := Option.some.inj accepted
    subst reduced
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [List.map_map]
    apply List.ext_getElem
    · simp
    · intro index inside other
      simp [Function.comp_def]
  · contradiction

structure Info where
  degree : ℕ
  reduced : Shape
  tailDegree : ℕ
  deriving DecidableEq

def metadata (shape : Shape) : Option Info :=
  (validate shape).bind (fun degree =>
    if shape.numVariables.val = 0 then none else
      (reducedShape shape).bind (fun reduced =>
        (validate reduced).map (fun tailDegree => ⟨degree,reduced,tailDegree⟩)))

theorem metadata_spec (shape : Shape) (info : Info) (accepted : metadata shape = some info) :
    validate shape = some info.degree ∧ shape.numVariables.val ≠ 0 ∧
      reducedShape shape = some info.reduced ∧ validate info.reduced = some info.tailDegree := by
  unfold metadata at accepted
  obtain ⟨degree,original,rest⟩ := Option.bind_eq_some_iff.mp accepted
  split at rest
  · contradiction
  · rename_i positive
    obtain ⟨reduced,built,mapped⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tailDegree,checked,same⟩ := Option.map_eq_some_iff.mp mapped
    cases same
    exact ⟨original,positive,built,checked⟩

def collect (first : Shape) : List Shape → Option (List Info)
  | [] => some []
  | shape::tail =>
      if shape.numVariables = first.numVariables ∧ shape.width = first.width then
        (metadata shape).bind (fun info => (collect first tail).map (fun rest => info::rest))
      else none

theorem collect_spec (first : Shape) (shapes : List Shape) (infos : List Info)
    (accepted : collect first shapes = some infos) :
    List.Forall₂ (fun shape info => shape.numVariables = first.numVariables ∧ shape.width = first.width ∧
      metadata shape = some info) shapes infos := by
  induction shapes generalizing infos with
  | nil => have same := Option.some.inj accepted; subst infos; exact .nil
  | cons shape tail ih =>
      unfold collect at accepted
      split at accepted
      · rename_i common
        obtain ⟨info,valid,mapped⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨rest,found,same⟩ := Option.map_eq_some_iff.mp mapped
        cases same
        exact .cons ⟨common.1,common.2,valid⟩ (ih rest found)
      · contradiction

def instanceCheck (shape : Shape) (info : Info) (certificate : Instance) : Bool :=
  NativeGoldPackedChecks.checkFirst shape certificate.first &&
    decide (certificate.rest.val.length = info.reduced.numVariables.val) &&
    certificate.rest.val.all (fun row => decide (row.val.length = info.tailDegree+1))

def checkInstances : List Shape → List Info → List Instance → Bool
  | [],[],[] => true
  | shape::shapes,info::infos,certificate::certificates =>
      instanceCheck shape info certificate && checkInstances shapes infos certificates
  | _,_,_ => false

theorem checkInstances_spec (shapes : List Shape) (infos : List Info) (certificates : List Instance)
    (checked : checkInstances shapes infos certificates = true) :
    shapes.length = infos.length ∧ shapes.length = certificates.length ∧
      List.Forall₂ (fun pair certificate => instanceCheck pair.1 pair.2 certificate = true) (shapes.zip infos) certificates := by
  induction shapes generalizing infos certificates with
  | nil =>
      cases infos <;> cases certificates <;> simp only [checkInstances,Bool.false_eq_true] at checked
      exact ⟨rfl,rfl,.nil⟩
  | cons shape shapes ih =>
      cases infos with
      | nil => simp only [checkInstances,Bool.false_eq_true] at checked
      | cons info infos =>
          cases certificates with
          | nil => simp only [checkInstances,Bool.false_eq_true] at checked
          | cons certificate certificates =>
              have both := Bool.and_eq_true_iff.mp checked
              have previous := ih infos certificates both.2
              exact ⟨by simpa only [List.length_cons] using congrArg Nat.succ previous.1,
                by simpa only [List.length_cons] using congrArg Nat.succ previous.2.1,
                .cons both.1 previous.2.2⟩

inductive Error where
  | empty | metadata | proofShape
  deriving DecidableEq

/-- Shape validation and the original proof guards precede every equality
or mixing draw. Statement binding uses the original ordered metadata only. -/
def beginVerify (transcript : Transcript) (statement : Statement) (proof : Proof) : Except Error (Transcript × List Info) :=
  match statement.val.head? with
  | none => .error .empty
  | some first =>
      match collect first statement.val with
      | none => .error .metadata
      | some infos =>
          if checkInstances statement.val infos proof.val then
            .ok (NativeGoldPackedZeroWire.bindStatement transcript statement,infos)
          else .error .proofShape

theorem beginVerify_spec (transcript bound : Transcript) (statement : Statement) (proof : Proof) (infos : List Info)
    (accepted : beginVerify transcript statement proof = .ok (bound,infos)) :
    bound = NativeGoldPackedZeroWire.bindStatement transcript statement ∧
      (∃ first, statement.val.head? = some first ∧ collect first statement.val = some infos) ∧
      checkInstances statement.val infos proof.val = true := by
  unfold beginVerify at accepted
  cases head : statement.val.head? with
  | none => simp only [head] at accepted; cases accepted
  | some first =>
      simp only [head] at accepted
      cases collected : collect first statement.val with
      | none => simp only [collected] at accepted; cases accepted
      | some data =>
          simp only [collected] at accepted
          split at accepted
          · rename_i checked
            obtain ⟨same,sameInfos⟩ := Prod.mk.inj (Except.ok.inj accepted)
            subst bound
            subst infos
            exact ⟨rfl,⟨first,rfl,collected⟩,checked⟩
          · contradiction

/-- Successful batch initialization derives both original getters and every
shape/first-message/tail-width guard at that same original ordinal. -/
theorem initialized_at (transcript bound : Transcript) (statement : Statement) (proof : Proof) (infos : List Info)
    (accepted : beginVerify transcript statement proof = .ok (bound,infos)) (index : Fin statement.val.length) :
    ∃ info certificate, infos[index.val]? = some info ∧ proof.val[index.val]? = some certificate ∧
      metadata (statement.val.get index) = some info ∧
      NativeGoldPackedChecks.checkFirst (statement.val.get index) certificate.first = true ∧
      certificate.rest.val.length = (statement.val.get index).numVariables.val-1 ∧
      ∀ row ∈ certificate.rest.val, row.val.length = info.tailDegree+1 := by
  have ready := beginVerify_spec transcript bound statement proof infos accepted
  obtain ⟨first,head,collected⟩ := ready.2.1
  have related := collect_spec first statement.val infos collected
  have checked := checkInstances_spec statement.val infos proof.val ready.2.2
  have infoInside : index.val < infos.length := by rw [←checked.1]; exact index.isLt
  have proofInside : index.val < proof.val.length := by rw [←checked.2.1]; exact index.isLt
  let info := infos[index.val]'infoInside
  let certificate := proof.val[index.val]'proofInside
  have same := (List.forall₂_iff_get.mp related).2 index.val index.isLt infoInside
  simp only [List.get_eq_getElem] at same
  have atPair := (List.forall₂_iff_get.mp checked.2.2).2 index.val
    (by simp only [List.length_zip]; omega) proofInside
  simp only [List.get_eq_getElem,List.getElem_zip] at atPair
  change instanceCheck (statement.val.get index) info certificate = true at atPair
  have native := metadata_spec (statement.val.get index) info same.2.2
  have reduced := reduced_spec _ info.reduced native.2.2.1
  simp only [instanceCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at atPair
  refine ⟨info,certificate,List.getElem?_eq_getElem infoInside,List.getElem?_eq_getElem proofInside,
    same.2.2,atPair.1.1,?_,atPair.2⟩
  exact atPair.1.2.trans reduced.1

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
