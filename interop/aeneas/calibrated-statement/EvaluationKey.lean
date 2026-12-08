namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

abbrev NttPair := Slice Std.U64 × Slice Std.U64

/-- Borrowed NTT key arrays. All indices into either family are bounded
by the calibrated dimensions before interpreting their contents. -/
structure PublicNttSlices where
  blind : Fin 728 → Bool → Slice NttPair
  switching : Slice NttPair
  blindCount : ∀ r h, (blind r h).val.length = 8
  switchCount : switching.val.length = 13
  blindSize : ∀ r h (l : Fin 8),
    let p := (blind r h).val[l.val]'(by rw [blindCount]; exact l.isLt)
    p.1.length = 1024 ∧ p.2.length = 1024
  switchSize : ∀ l : Fin 13,
    let p := switching.val[l.val]'(by rw [switchCount]; exact l.isLt)
    p.1.length = 1024 ∧ p.2.length = 1024

def nttValue (x : Std.U64) := NativeFieldRepresentation.goldValue (wireWord x)

def evaluationPair (p : NttPair) : NativeBlindRotation.Cipher NativeFields.goldilocksModulus 1024 :=
  fun side i => if side then nttValue p.2.val[i.val]! else nttValue p.1.val[i.val]!

def evaluationKey (k : PublicNttSlices) : ConstructedGoldPbsEvaluationSetup.EvaluationKey where
  blind := fun r h l => evaluationPair ((k.blind r h).val[l.val]'(by rw [k.blindCount]; exact l.isLt))
  switching := fun l => evaluationPair (k.switching.val[l.val]'(by rw [k.switchCount]; exact l.isLt))

/-- The extracted selected row writes the direct evaluation-key commitment
input for every legal choice of table, row and lane. -/
theorem evaluation_key_row (k : PublicNttSlices) (c : core.marker.Copy Std.U64) (v : Slice Std.U64)
    (row component : Std.Usize) (active : row.val < 728) (allocated : v.length = 2097152)
    (half : Bool) (digit : Fin 8) (slot : component.val = ConstructedGoldPbsBlindSplit.slot half digit) :
    let r : Fin 728 := ⟨row.val,active⟩
    ∃ out, statement.blind_component_row c v 1024#usize 1048576#usize row
      (k.blind r false) (k.blind r true) component 8#usize = ok out ∧
      ∀ i : Fin 1024,
        let line := ConstructedGoldPbsBlindSetup.line (fun rr => (evaluationKey k).blind rr half digit)
        let j := row.val * 1024 + i.val
        nttValue out[j]! = line j ∧ nttValue out[1048576+j]! = line (1048576+j) := by
  dsimp only
  rw [blind_component_row_eq,blind_component_at _ _ (k.blindCount ..) (k.blindCount ..) half digit component slot]
  cases half <;> apply blind_write_read <;> first
    | exact allocated
    | exact (k.blindSize ..).1
    | exact (k.blindSize ..).2
    | intro i
      exact ⟨rfl,rfl⟩

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalVerifier MeasureTheory in
/-- Lifetime bound for modeled verification provisioned with these shaped
Rust key slices, including caller work and rejected adaptive submissions. -/
theorem evaluation_key_adaptive_work_128 {M : Type} (ctx : Context M) (k : PublicNttSlices)
    (root : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) 2048)
    (initial : M) (a : Machine) (coins : Measure PrivateCoinReplay.Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (OracleProgram.run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (OracleProgram.run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let pre := ConstructedGoldPbsEvaluationSetup.setup ctx (evaluationKey k) root
      (ConstructedGoldPbsExternalPacketCodec.decode initial)
    let μ := coins.prod InputIndexedOracle.law
    (2 : ENNReal)^128 * μ {x | ∃ n, badAt ctx.bundle pre a x n} ≤ expectedServiceWork ctx.bundle pre a μ :=
  ConstructedGoldPbsEvaluationSetup.calibrated_adaptive_work_128 ctx (evaluationKey k) root initial a coins
    cache reachable backend profile single batch small

end HasteBootsExtractedStatement
