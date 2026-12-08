module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSoundness
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableRoot
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

private theorem accepted_load {M : Type} (c : Context M) (mem : M) (w : World)
    (accepted : ConstructedGoldPbsExperiment.Accepted c mem w) :
    ∃ word, c.runtime.tables.load 10 = some word := by
  obtain ⟨prior,reached,work,progress,computed⟩ := accepted
  let orig := ConstructedGoldClassicalStandardEntry.original c
  obtain ⟨link⟩ := ConstructedGoldPbsNttLinks.link (ctx := orig) mem work progress computed (List.Sublist.refl _) 0 (Nat.zero_le _)
  have sizes := ConstructedGoldPbsNttLinks.shape (ctx := orig) mem work progress computed
  have facts := NativeGoldNttRelationProgram.initialized link.context c.batch link.child.memory w link.child.work link.child.completion link.checked
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ w link.child.work.bound facts.binding
  have loaded : c.runtime.tables.load (NativeGoldNttRelationWire.log reached.product.front.shape.polynomialSize.val) = some link.child.work.bound.root :=
    bound.2.2.1
  rw [sizes.1] at loaded
  exact ⟨_,loaded⟩

private theorem decoded_tables {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (w : World) (bytes : Input) (c : Context M) (mem : M)
    (parsed : (OracleProgram.run (setup ctx key decode) w).run.1.decode bytes = some (c,mem)) : c.runtime.tables = ctx.runtime.tables := by
  simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,ConstructedGoldPbsExternalSetup.deploy] at parsed
  cases found : decode bytes with
  | none => simp [found] at parsed
  | some packet =>
    simp only [found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at parsed
    obtain ⟨rfl,rfl⟩ := parsed
    rfl

/-- Each accepted packet loads the size-1024 transform root from the trusted
cache. A missing entry rules out incorrect acceptance at every horizon. -/
theorem cached_root_or_safe {M : Type} (ctx : Context M) (key : Key)
    (decode : Input → Option (Packet M)) (a : Machine) (cache : ConcreteNTTGoldCacheRCU.Machine)
    (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)) ∨
      {e : Tape × World | ∃ n, badAt ctx.bundle (setup ctx key decode) a e n} = ∅ := by
  classical
  by_cases prim : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))
  · exact Or.inl prim
  right
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro e ⟨n,_,c,mem,decoded,pass,_⟩
  obtain ⟨word,loaded⟩ := accepted_load c mem e.2 pass.2.2.2
  rw [decoded_tables ctx key decode e.2 _ c mem decoded,backend] at loaded
  apply prim
  rw [backend]
  exact ConstructedGoldPbsTableRoot.observed_primitive cache reachable word loaded

/-- The adaptive risk inequality for the concrete cache backend, including
runs that start without a size-1024 table. -/
theorem cached_external_risk {M : Type} (ctx : Context M) (key : Key)
    (decode : Input → Option (Packet M)) (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^157) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) := by
  rcases cached_root_or_safe ctx key decode a cache reachable backend with primitive | empty
  · exact adaptive_external_risk ctx key decode a coins dummy primitive
  · intro pre μ
    change μ {e | ∃ n, badAt ctx.bundle (setup ctx key decode) a e n} ≤ _
    rw [empty,measure_empty]
    exact zero_le

/-- The resource test for a deployment observing a reachable native-model cache. -/
theorem cached_external_work_128 {M : Type} (ctx : Context M) (key : Key)
    (decode : Input → Option (Packet M)) (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    let V := ∫⁻ e, externalOracleWork ctx key decode a e ∂μ
    let X := ∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ
    V + 65537*X ≤ (15*2^25 : ENNReal)*W →
      (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  rcases cached_root_or_safe ctx key decode a cache reachable backend with primitive | empty
  · exact adaptive_external_work_of_budget ctx key decode a coins dummy primitive
  · intro pre μ W V X _
    change _ * μ {e | ∃ n, badAt ctx.bundle (setup ctx key decode) a e n} ≤ W
    rw [empty,measure_empty,mul_zero]
    exact zero_le

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
