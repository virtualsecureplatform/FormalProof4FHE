module
public import FormalProof4FHE.HasteBoots.WhirDemandConflict

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFalseOpening
noncomputable section
open WhirStageReader (Spec Package stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Setup Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirRepresentative (step)
open WhirReaderChoice (Plan)
open WhirPreludeCases (tape)
open WhirPacketMass (logs weight mass)
open WhirMerkleCache (past stable)
open WhirChosenAudit (fails)
open WhirLogReplay (raw execution passed)
open WhirMainInner (Inner)
open WhirMainStages (opening)
open WhirStageAudit (Pair)
open WhirMainReconstruct (readers)
open WhirMainObserved (chain)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache)
open WhirObservedAudit (extra)

variable {br ks : Setup} {n m k rl rr pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (packets : Parent → Package l z br ks n m k)
    (x y : Machine k q) (lc rc : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))

def wrong {p r : ℕ} (spec : Spec p r) (msg : WhirStageReader.Message spec)
    (seed : Machine k q) (c : Digest) (w : World) :=
  WhirMainRaw.Execution (step k) prog w c fuel pr (bits pow18) seed spec msg ∧
  ¬ Inner (opening spec msg pr)

/-- A false polynomial conclusion matters only on a returned packet with both stage traces. -/
def bad :=
  {w : World | ∃ parent p, ∃ o : Output k,
    (history (step k) q prog w).1 = .inr (some (parent,p,o)) ∧
    Pair l z pr fuel packets parent w (history (step k) q prog w).2 ∧
    (wrong pow18 pr q fuel prog _ (packets parent).left.payload x lc w ∨
     wrong pow18 pr q fuel prog _ (packets parent).right.payload y rc w)}

theorem determined (u v : World)
    (eq : (past (step k) prog q u).run = (past (step k) prog q v).run)
    (h : u ∈ bad l z pow18 pr q fuel packets x y lc rc prog) :
    v ∈ bad l z pow18 pr q fuel packets x y lc rc prog := by
  obtain ⟨parent,p,o,hit,⟨a,b⟩,miss⟩ := h
  rw [(stable (step k) prog (le_refl q) v u eq).1] at hit
  refine ⟨parent,p,o,hit,⟨⟨passed _ _ eq a.1,a.2⟩,⟨passed _ _ eq b.1,b.2⟩⟩,?_⟩
  rcases miss with ⟨run,no⟩ | ⟨run,no⟩
  · exact Or.inl ⟨raw (step k) prog lc fuel pr (bits pow18) x _ _ eq run,no⟩
  · exact Or.inr ⟨raw (step k) prog rc fuel pr (bits pow18) y _ _ eq run,no⟩

def observed (maps : Plan) :=
  {w : World | ∃ parent p, ∃ o : Output k,
    (history (step k) q prog w).1 = .inr (some (parent,p,o)) ∧
    Pair l z pr fuel packets parent w (history (step k) q prog w).2 ∧
    ((WhirMainObserved.Execution (step k) prog w lc fuel pr (bits pow18) x _
        (packets parent).left.payload maps.1 ∧
      ¬ Inner (opening _ (packets parent).left.payload pr)) ∨
     (WhirMainObserved.Execution (step k) prog w rc fuel pr (bits pow18) y _
        (packets parent).right.payload maps.2 ∧
      ¬ Inner (opening _ (packets parent).right.payload pr)))}

theorem observedReplay (maps : Plan) (u v : World)
    (eq : (past (step k) prog q u).run = (past (step k) prog q v).run)
    (h : u ∈ observed l z pow18 pr q fuel packets x y lc rc prog maps) :
    v ∈ observed l z pow18 pr q fuel packets x y lc rc prog maps := by
  obtain ⟨parent,p,o,hit,⟨a,b⟩,miss⟩ := h
  rw [(stable (step k) prog (le_refl q) v u eq).1] at hit
  refine ⟨parent,p,o,hit,⟨⟨passed _ _ eq a.1,a.2⟩,⟨passed _ _ eq b.1,b.2⟩⟩,?_⟩
  rcases miss with ⟨run,no⟩ | ⟨run,no⟩
  · exact Or.inl ⟨execution (step k) prog lc fuel pr (bits pow18) x _ _ maps.1 eq run,no⟩
  · exact Or.inr ⟨execution (step k) prog rc fuel pr (bits pow18) y _ _ maps.2 eq run,no⟩

theorem price (maps : Plan) :
    law (observed l z pow18 pr q fuel packets x y lc rc prog maps) ≤ extra q := by
  let a := readers (step k) lc pr (bits pow18) x l maps.1
  let b := readers (step k) rc pr (bits pow18) y z maps.2
  obtain ⟨el,sl,hl⟩ := WhirMainInner.sound pr (bits pow18) a (step k) prog
  obtain ⟨er,sr,hr⟩ := WhirMainInner.sound pr (bits pow18) b (step k) prog
  let e := el ∪ er
  have se := (measure_union_le el er (μ := law)).trans (add_le_add sl sr)
  obtain ⟨f,sf,hf⟩ := WhirVeilOffsets.sound pr l (step k) prog q
  obtain ⟨j,sj,hj⟩ := WhirVeilOffsets.sound pr z (step k) prog q
  have safe : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | Collision (cache (step k) prog q u)}
  let allBad := WhirTotalView.bad ∪ (e ∪ ((f ∪ j) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32)))
  refine (measure_mono (t := allBad) ?_).trans ?_
  swap
  · refine (measure_union_le _ _).trans ?_
    rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans
      ((add_le_add se ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add sf sj))
        ((measure_union_le _ _).trans (add_le_add safe timing))))).trans le_rfl)
  rintro w ⟨parent,p,o,hit,draws,fail⟩
  by_contra outside
  unfold allBad at outside
  rw [Set.mem_union,not_or] at outside
  obtain ⟨good,out⟩ := outside
  simp only [e,lost,Set.mem_union,Set.mem_ofPred_eq,not_or] at out
  have leftSound := hf w out.2.1.1
  have rightSound := hj w out.2.1.2
  have timely := out.2.2.2
  have clean := out.2.2.1
  rcases fail with ⟨run,no⟩ | ⟨run,no⟩
  · exact no (hl w out.1.1 _ (chain (step k) prog w lc fuel pr (bits pow18) x l maps.1
      (packets parent).leftWidth _ draws.1 good timely clean leftSound run))
  · exact no (hr w out.1.2 _ (chain (step k) prog w rc fuel pr (bits pow18) y z maps.2
      (packets parent).rightWidth _ draws.2 good timely clean rightSound run))

def residual (maps : Plan) :=
  bad l z pow18 pr q fuel packets x y lc rc prog \
    observed l z pow18 pr q fuel packets x y lc rc prog maps

theorem subset (maps : Plan) :
    residual l z pow18 pr q fuel packets x y lc rc prog maps ⊆
    fails l z pow18 pr q fuel packets x y lc rc prog maps := by
  rintro w ⟨⟨parent,p,o,hit,pair,miss⟩,no⟩
  refine ⟨parent,p,o,hit,?_⟩
  rcases miss with ⟨run,h⟩ | ⟨run,h⟩
  · exact Or.inl ⟨run,fun ok => no ⟨parent,p,o,hit,pair,Or.inl ⟨ok,h⟩⟩⟩
  · exact Or.inr ⟨run,fun ok => no ⟨parent,p,o,hit,pair,Or.inr ⟨ok,h⟩⟩⟩

def count (s : Set World) :=
  ∑ a ∈ (logs (step k) prog q).filter (fun a => tape a ∈ s), weight a

theorem exactBad :
    law (bad l z pow18 pr q fuel packets x y lc rc prog) =
    count q prog (bad l z pow18 pr q fuel packets x y lc rc prog) :=
  mass (step k) prog q _ (determined l z pow18 pr q fuel packets x y lc rc prog)

theorem exactResidual (maps : Plan) :
    law (residual l z pow18 pr q fuel packets x y lc rc prog maps) =
    count q prog (residual l z pow18 pr q fuel packets x y lc rc prog maps) := by
  apply mass
  rintro u v eq ⟨h,no⟩
  exact ⟨determined l z pow18 pr q fuel packets x y lc rc prog u v eq h,
    fun a => no (observedReplay l z pow18 pr q fuel packets x y lc rc prog maps v u eq.symm a)⟩

theorem bound (maps : Plan) :
    law (bad l z pow18 pr q fuel packets x y lc rc prog) ≤
      extra q + law (residual l z pow18 pr q fuel packets x y lc rc prog maps) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (price l z pow18 pr q fuel packets x y lc rc prog maps) le_rfl))
  intro w hw
  by_cases h : w ∈ observed l z pow18 pr q fuel packets x y lc rc prog maps
  · exact Or.inl h
  · exact Or.inr ⟨hw,h⟩

theorem forget {p r : ℕ} {spec : Spec p r} {msg : WhirStageReader.Message spec}
    {seed : Machine k q} {c : Digest} {w : World} {maps : WhirMainReconstruct.Caches}
    (ok : WhirMainObserved.Execution (step k) prog w c fuel pr (bits pow18) seed spec msg maps) :
    WhirMainRaw.Execution (step k) prog w c fuel pr (bits pow18) seed spec msg := by
  obtain ⟨d,h,_⟩ := (WhirMainDemand.characterize _ _ _ _ _ _ _ _ _ _ _).mp ok
  apply (WhirLogReplay.raw_iff _ _ _ _ _ _ _ _ _).mpr
  exact h.2 _ ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem included (maps : Plan) :
    observed l z pow18 pr q fuel packets x y lc rc prog maps ⊆
    bad l z pow18 pr q fuel packets x y lc rc prog := by
  rintro w ⟨parent,p,o,hit,pair,miss⟩
  refine ⟨parent,p,o,hit,pair,?_⟩
  rcases miss with ⟨run,h⟩ | ⟨run,h⟩
  · exact Or.inl ⟨forget _ _ _ _ _ run,h⟩
  · exact Or.inr ⟨forget _ _ _ _ _ run,h⟩

theorem exactObserved (maps : Plan) :
    law (observed l z pow18 pr q fuel packets x y lc rc prog maps) =
    count q prog (observed l z pow18 pr q fuel packets x y lc rc prog maps) :=
  mass (step k) prog q _ (observedReplay l z pow18 pr q fuel packets x y lc rc prog maps)

theorem partition (maps : Plan) :
    law (bad l z pow18 pr q fuel packets x y lc rc prog) =
    law (observed l z pow18 pr q fuel packets x y lc rc prog maps) +
    law (residual l z pow18 pr q fuel packets x y lc rc prog maps) := by
  rw [exactBad,exactObserved,exactResidual]
  unfold count
  let seen := observed l z pow18 pr q fuel packets x y lc rc prog maps
  let all := bad l z pow18 pr q fuel packets x y lc rc prog
  let ts := logs (step k) prog q
  have eq : (ts.filter fun a => tape a ∈ all).filter (fun a => tape a ∈ seen) =
      ts.filter (fun a => tape a ∈ seen) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,included l z pow18 pr q fuel packets x y lc rc prog maps h.2⟩,h.2⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not (ts.filter fun a => tape a ∈ all)
    (fun a => tape a ∈ seen) weight
  have diff : ((ts.filter fun a => tape a ∈ all).filter fun a => tape a ∉ seen) =
      ts.filter (fun a => tape a ∈ residual l z pow18 pr q fuel packets x y lc rc prog maps) := by
    ext a
    simp only [Finset.mem_filter,residual,Set.mem_sdiff,all,seen,and_assoc]
  rw [eq,diff] at h
  exact h.symm

open WhirMainStages (charge)
open WhirPriorScalars (rate)

theorem numeric (hq : q ≤ 2^46) :
    9 * extra q ≤ 8 * (1 / 2^81) := by
  have cap : extra q ≤ extra (2^46) := by
    unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  refine (mul_le_mul_of_nonneg_left cap (by norm_num : (0 : ENNReal) ≤ 9)).trans ?_
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem relative (hq : q ≤ 2^46) (maps : Plan)
    (cover : 8 * count q prog (bad l z pow18 pr q fuel packets x y lc rc prog) ≤
      9 * count q prog (observed l z pow18 pr q fuel packets x y lc rc prog maps)) :
    law (bad l z pow18 pr q fuel packets x y lc rc prog) ≤ 1 / 2^81 := by
  rw [← exactBad,← exactObserved] at cover
  have h := cover.trans ((mul_le_mul_of_nonneg_left (price l z pow18 pr q fuel packets x y lc rc prog maps) (by norm_num : (0 : ENNReal) ≤ 9)).trans
    (numeric q hq))
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (8 : ENNReal) ≠ 0) (by finiteness)).mp h

end
end FormalProof4FHE.HasteBoots.WhirFalseOpening
