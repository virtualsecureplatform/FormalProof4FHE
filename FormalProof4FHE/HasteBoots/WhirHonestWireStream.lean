module
public import FormalProof4FHE.HasteBoots.WhirHonestWireTrees
import all FormalProof4FHE.HasteBoots.WhirHonestNonceScope
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireStream
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirHonestWireKeys (Clean Outside join)
open WhirHonestWireTrees (Good concat blank)
open WhirHonestNonceScope (Scoped field chain)
open WhirForkExecution (Check next scalar)
open WhirGoldFour (K)
open WhirDeltaParent (parent frames)
noncomputable section

def Plain (x : Input) := Outside x ∧ (x.head? ≠ some 1 ∨ 134 < x.length)
def Front (x : Input) := x.head? = some 0
variable {A B : Type} (w : World)

theorem fromScope {p : OracleProgram.Program A} (ok : Scoped Plain p) : Good w p := by
  intro x mem
  obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp mem
  have clean := ok (WhirSharedMachine.shared w) o ho
  have hx : Plain x := by
    cases o <;> simp only [WhirMerkleCache.keyOf] at eq
    · contradiction
    all_goals split at eq <;> cases eq; exact clean
  refine ⟨hx.1,?_⟩
  rintro l j p rfl
  rcases hx.2 with h|h
  · exact (h rfl).elim
  rw [WhirMultiProof.node_length] at h
  omega

theorem extend {x : Input} (ok : Front x) (tail : Input) : Front (x ++ tail) :=
  WhirHonestAdaptiveSumcheck.extend ok (List.prefix_append _ _)

def Keeps (p : Check A) (test : A → Prop) :=
  Good w p ∧ ∀ a, answer p w = some a → test a

theorem ret (a : A) {test : A → Prop} (h : test a) : Keeps w (.pure (some a)) test :=
  ⟨blank _ _,fun _ eq => (Option.some.inj eq) ▸ h⟩

theorem stop {test : A → Prop} : Keeps w (.pure none) test :=
  ⟨blank _ _,fun _ eq => by cases eq⟩

theorem seq {p : Check A} {f : A → Check B} {P : A → Prop} {Q : B → Prop}
    (a : Keeps w p P) (b : ∀ x, P x → Keeps w (f x) Q) : Keeps w (next p f) Q := by
  unfold Keeps Good next
  rw [concat]
  have result {D E : Type} (x : OracleProgram.Program D) (g : D → OracleProgram.Program E) :
      answer (OracleProgram.bind x g) w = answer (g (answer x w)) w := by
    unfold answer
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rw [result]
  cases h : answer p w with
  | none =>
    exact ⟨join a.1 (blank _ _),fun _ eq => by cases eq⟩
  | some x =>
    have t := b x (a.2 x h)
    exact ⟨join a.1 t.1,t.2⟩

private theorem receipt (xs : Input) : Plain (utf8 "HasteBoots consumed field bytes v1" ++ xs) :=
  ⟨(by decide : some (72 : Byte) ≠ some 76 ∧ some (72 : Byte) ≠ some 33 ∧
    some (72 : Byte) ≠ some 39),Or.inl (by decide : some (72 : Byte) ≠ some 1)⟩

theorem draw (pr : Digest) (fuel : ℕ) (tag pre : Input) (h : Front pre) :
    Keeps w (scalar pr fuel tag pre) (fun a => Front a.1) := by
  constructor
  · apply fromScope
    unfold scalar TypedFieldRequest.extension NativeExtensionRequest.request
    apply chain
    · apply field _ _ _ _ receipt
      have head : (beginField (NativeExtensionRequest.prepare
          (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7) tag NativeFields.goldilocksModulus 4).run.1.pending.input.head? =
          some 0 := by
        cases pre with
        | nil => cases h
        | cons => exact h
      unfold Plain Outside
      rw [head]
      exact ⟨by decide,Or.inl (by decide)⟩
    · intro status
      cases status with
      | suspended _ => exact WhirHonestNonceScope.blank _
      | finished st tr =>
        dsimp only
        unfold WhirForkExecution.guard
        split <;> exact WhirHonestNonceScope.blank _
  · intro a eq
    have done := WhirForkExecution.sampled pr fuel (w := w) (tag := tag) (pre := pre)
      (log := path (scalar pr fuel tag pre) w) (x := a) ⟨eq,List.Sublist.refl _⟩
    exact WhirHonestAdaptiveSumcheck.extend h (WhirGateLoop.receipt done).2

private theorem parentKey (pr : Digest) (p : WhirDeltaParent.Parent) (ys : Input)
    (big : 117 < ys.length) : Plain ((parent pr p).input ++ ys) := by
  have lb : 17 ≤ (parent pr p).input.length := by
    unfold parent frames
    cases p.early <;> simp only [List.nil_append,List.cons_append,TranscriptFrame.encodeMany,
      List.length_append,TranscriptFrame.encode_length] <;> omega
  refine ⟨?_,Or.inr (by rw [List.length_append]; omega)⟩
  unfold parent frames Outside
  cases p.early with
  | nil => exact (by decide : some (1 : Byte) ≠ some 76 ∧ some (1 : Byte) ≠ some 33 ∧ some (1 : Byte) ≠ some 39)
  | cons f fs =>
    change some (⟨f.kind.val,by omega⟩ : Byte) ≠ some 76 ∧
      some (⟨f.kind.val,by omega⟩ : Byte) ≠ some 33 ∧ some (⟨f.kind.val,by omega⟩ : Byte) ≠ some 39
    simp only [ne_eq,Option.some.injEq,Fin.ext_iff]
    omega

private theorem fork (pr : Digest) (p : WhirDeltaParent.Parent) :
    Scoped Plain (WhirDeltaExecution.beginChild pr p) := by
  unfold WhirDeltaExecution.beginChild
  apply chain _ (fun _ => WhirHonestNonceScope.blank _)
  intro w o mem
  unfold WhirDeltaParent.fork at mem
  rw [TypedTranscriptChild.run_forkCore] at mem
  simp only [TypedTranscriptChild.forkCoreExecute,TypedTranscriptChild.identityExecute,
    forkChild,challengeBytes,checkpoint,finishField,NativeTranscript.receipt,NativeTranscript.query,beginField,
    ObservationReplay.run_bind,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
    List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  have len : (WhirDeltaParent.label).length = 35 := by decide +kernel
  have ctx : (WhirDeltaParent.context).length = 29 := by decide +kernel
  have label : (utf8 "classical child seed").length = 20 := by decide +kernel
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · unfold WhirHonestNonceScope.cleanFor
    simp only [absorb,List.append_assoc]
    apply parentKey
    simp only [List.length_append,TranscriptFrame.encode_length,len,ctx,label,TranscriptFrame.littleEndian_length]
    omega
  · trivial
  · unfold WhirHonestNonceScope.cleanFor
    simp only [absorb,List.append_assoc]
    apply parentKey
    simp only [List.length_append,TranscriptFrame.encode_length,len,ctx,label,TranscriptFrame.littleEndian_length]
    omega
  · trivial
  · trivial
  · exact receipt _

theorem child (pr : Digest) (p : WhirDeltaParent.Parent) :
    Keeps w (WhirDeltaExecution.beginChild pr p) (fun t => Front t.input) := by
  refine ⟨fromScope w (fork pr p),?_⟩
  intro t eq
  unfold answer WhirDeltaExecution.beginChild at eq
  rw [OracleProgram.run_bind,ObservationReplay.run_bind] at eq
  change (OracleProgram.run (WhirDeltaParent.fork pr p) (WhirSharedMachine.shared w)).run.1.2.bytes = some t at eq
  rw [WhirDeltaParent.actual] at eq
  cases Option.some.inj eq
  obtain ⟨_,h⟩ := WhirDeltaParent.child_header pr p w
  unfold Front
  rw [h]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestWireStream
