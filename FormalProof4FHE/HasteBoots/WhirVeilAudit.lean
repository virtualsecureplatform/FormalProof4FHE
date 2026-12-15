module
public import FormalProof4FHE.HasteBoots.WhirMainPath
public import FormalProof4FHE.HasteBoots.WhirMainEvidence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirVeilAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Report Machine charge)
open WhirPriorScalars (rate)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}
open WhirLiftTerminal (jobs)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirMultiplicity (publicData)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirJointBatch (main)
open WhirStageAudit (audit Certificate missed)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

open WhirAuthenticatedChain (All Slot many)
variable (x y : Machine k q)
    (slots : Fin 6 → Slot (WhirForkExecution.Check (WhirForkVerifier.Result k))
      (Option (WhirForkVerifier.Result k)))

def Rounds (limit : ℕ) {p r : ℕ} (spec : Spec p r) (m : WhirStageReader.Message spec)
    (reader : Machine k q) (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (u : World) :=
  (WhirMainEvidence.Checks (step k) prog u slots pr (WhirMainStages.bits pow18) reader spec m ∨
    ∃ context, WhirMainPath.Path (step k) prog u slots context limit pr
      (WhirMainStages.bits pow18) reader spec m) →
    WhirMainFold.Chain (step k) prog q
      (WhirMainInner.schedule pr (WhirMainStages.bits pow18) reader) u
      (WhirMainInner.node pr (WhirMainStages.bits pow18) reader (WhirMainStages.opening spec m pr))

omit [NeZero k] in
theorem resizeSound {p r p' : ℕ} (spec : Spec p r) (h : p = p')
    {prog : WhirForkExecution.Check (WhirForkVerifier.Result k)} {u : World}
    (ok : WhirVeilOffsets.Sound pr spec (step k) prog q u) :
    WhirVeilOffsets.Sound pr (WhirStageReader.resize spec h) (step k) prog q u := by
  subst p'
  exact ok

open WhirMerkleCache (cache)
open WhirMultiProof (Collision)

omit [NeZero k] in
theorem seven (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) :
    law {u | ¬ (All (step k) prog q slots u ∧ ¬ Collision (cache (step k) prog q u))} ≤
      ((7 : ℕ) : ENNReal) * WhirAuthenticatedChain.cost q := by
  have coll : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (many (step k) prog q slots) coll).trans ?_))
  · intro u h
    by_cases hu : All (step k) prog q slots u
    · exact Or.inr (Classical.byContradiction fun nh => h ⟨hu,nh⟩)
    · exact Or.inl hu
  · norm_num
    exact le_of_eq (by ring)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, (All (step k) prog q slots u ∧ ¬ Collision (cache (step k) prog q u)) ∧
      u ∉ WhirTotalView.bad ∧ u ∉ WhirSeedPrefix.bad (step k) prog q 32 ∧
      WhirVeilOffsets.Sound pr l (step k) prog q u ∧
      WhirVeilOffsets.Sound pr z (step k) prog q u ∧
      ∀ parent p (o : Output k),
        (history (step k) q prog u).1 = .inr (some (parent,p,o)) →
        Report (index := index) l z pow18 pr q fuel attempts packets ctx left right x y prog u parent p o ∧
        WhirStageAudit.Pair l z pr fuel packets parent u (history (step k) q prog u).2 ∧
        Rounds pow18 pr q slots fuel _ (packets parent).left.payload x prog u ∧
        Rounds pow18 pr q slots fuel _ (packets parent).right.payload y prog u

def extra (q : ℕ) := (charge q + charge q) + ((WhirVeilOffsets.cost q + WhirVeilOffsets.cost q) +
  (((7 : ℕ) : ENNReal) * WhirAuthenticatedChain.cost q +
    (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32)))

theorem numeric (hq : q ≤ 2^46) :
    (1 / 2^81 : ENNReal) + extra q ≤ 1 / 2^80 := by
  have cap : extra q ≤ extra (2^46) := by unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk; gcongr
  refine (add_le_add le_rfl cap).trans ?_
  have small : WhirVeilOffsets.cost (2^46) ≤ (1 / 2^160 : ENNReal) := by
    have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
    unfold WhirVeilOffsets.cost rate
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  have tiny : ((7 : ℕ) : ENNReal) * WhirAuthenticatedChain.cost (2^46) ≤ 1 / 2^160 := by
    refine (WhirAuthenticatedChain.eight_cost (n := 7) (q := 2^46)
      (by decide) (by decide +kernel)).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_one,
      ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
    rw [show (381 : ℕ) = 181 + 200 from rfl,pow_add]
    norm_num
  have time := WhirSeedPrefix.full32 (2^46) le_rfl
  have last : ((7 : ℕ) : ENNReal) * WhirAuthenticatedChain.cost (2^46) +
      (WhirSeedPrefix.risk (2^46) 32 + WhirSeedPrefix.risk (2^46) 32) ≤ 1 / 2^159 := by
    refine (add_le_add tiny time).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  unfold extra
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add small small) last))).trans ?_
  unfold charge
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num

theorem combine {bound total : ENNReal}
    (cap : bound + extra q ≤ total)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨e,se,he⟩ := WhirMainStages.combine l z pow18 pr q fuel attempts mode packets ctx
    left right x y le_rfl ok
  obtain ⟨f,sf,hf⟩ := WhirVeilOffsets.sound pr l (step k) prog q
  obtain ⟨j,sj,hj⟩ := WhirVeilOffsets.sound pr z (step k) prog q
  rw [extra,← add_assoc] at cap
  have safe := seven q slots prog
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | ¬ (All (step k) prog q slots u ∧ ¬ Collision (cache (step k) prog q u))}
  refine ⟨WhirTotalView.bad ∪ (e ∪ ((f ∪ j) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32))),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans
      ((add_le_add se ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add sf sj))
        ((measure_union_le _ _).trans (add_le_add safe timing))))).trans cap)
  intro w outside
  rw [Set.mem_union,not_or] at outside
  obtain ⟨good,out⟩ := outside
  simp only [lost,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at out
  have leftSound := hf w out.2.1.1
  have rightSound := hj w out.2.1.2
  have timely := out.2.2.2
  have clean := out.2.2.1
  refine ⟨clean,good,timely,leftSound,rightSound,?_⟩
  intro a p o hit
  obtain ⟨rep,dl,dr⟩ := he w out.1 a p o hit
  have lz := resizeSound pr q l (packets a).leftWidth leftSound
  have rz := resizeSound pr q z (packets a).rightWidth rightSound
  refine ⟨rep,⟨dl,dr⟩,?_,?_⟩
  · rintro (evidence | ⟨context,path⟩)
    · exact WhirMainEvidence.chain (step k) prog w slots pr (WhirMainStages.bits pow18) x _ _
        clean.1 clean.2 lz dl evidence
    · exact WhirMainPath.chain (step k) prog w slots context fuel pr (WhirMainStages.bits pow18) x _ _
        good timely clean.1 clean.2 lz dl path
  · rintro (evidence | ⟨context,path⟩)
    · exact WhirMainEvidence.chain (step k) prog w slots pr (WhirMainStages.bits pow18) y _ _
        clean.1 clean.2 rz dr evidence
    · exact WhirMainPath.chain (step k) prog w slots context fuel pr (WhirMainStages.bits pow18) y _ _
        good timely clean.1 clean.2 rz dr path

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y slots (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y slots (numeric q hq)
    (WhirStageAudit.localBound l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y slots (numeric q hq)
    (WhirStageAudit.original l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y slots (by
    rw [add_right_comm _ _ (extra q),add_right_comm (1 / 2^81 : ENNReal)]
    exact add_le_add (add_le_add (numeric q hq) le_rfl) le_rfl)
    (WhirStageAudit.unchanged l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirVeilAudit
