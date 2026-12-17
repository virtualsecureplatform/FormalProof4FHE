module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePlan

@[expose] public section
/-! Charge registry validity, scalar sampling and all adaptive nonce searches
for the grouped BR check, with the assignment produced by the prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMineBound
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeMinePlan (Packet cfg msg search included data)
open WhirHonestNativeOpenings (Assigned)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeGroupPacket (opening)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeMinePrefix (log)
open WhirHonestCompleteClear (Safe risk)
open WhirHonestMining (Good)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
open OracleProgram (Program)
open WhirParameters (goldExt4Size)
noncomputable section

theorem price : (1 / 2^468 : ENNReal) + (risk 9 (2^47) + 15 / 2^133) ≤ 1 / 2^129 := by
  have scalar : risk 9 (2^47) ≤ ((2^47 : ℕ) : ENNReal) * (1 / 2^183) +
      ((2^47 : ℕ) : ENNReal) * ((2^20 : ℕ) / (goldExt4Size : ENNReal)) :=
    add_le_add (mul_le_mul' le_rfl (WhirHonestCompletionPrice.nine 9 (by decide))) le_rfl
  refine (add_le_add le_rfl (add_le_add scalar le_rfl)).trans ?_
  have nz : 0 < goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (468 : ℕ) = 234 + 234 from rfl,pow_add]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

variable (t : Trusted) (x y : Ciphertext 728) (lc : Digest)
    {S R : Type} {q g : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (v : Blinding 186) (pick : Program Packet)
    (w : World) (z : Packet)
local notation "P" => search t x y lc pr grind base 9 v

def Ready := Assigned pr z.mem v (rows t x y) z.cfg z.msg (input v z.mem pr z.cfg)

def Pass := ∃ valid : WhirTableSlots.Valid (main t x y w lc) (2^39), ∀ parent : Parent,
  WhirGroundQueries.answer (WhirMainWire.verify lc 9 pr grind base (cfg pr v z) (msg pr v z) _
    (WhirTableInput.payload (opening t x y w lc valid pr grind base 9 z.cfg z.msg v z.mem)
      186 (by decide) parent)) w = some ()

theorem run (plain : v.rows = 0) (hp : cost pick w ≤ 2^46) (chosen : value pick w = z)
    (h : Ready t x y pr v z) (valid : WhirTableSlots.Valid (main t x y w lc) (2^39))
    (safe : Safe pr 9 w (log pick P w)) (good : Good g 267 w) :
    Pass t x y lc pr grind base v w z := by
  refine ⟨valid,fun parent => ?_⟩
  have sub := included t x y lc pr grind base 9 v z w valid pick (by decide) hp chosen
  have gen := WhirHonestNativeGroupSide.generated t x y w lc (data t x y pr v z) valid
    pr grind base 9 (cfg pr v z) (msg pr v z) (WhirHonestNativeContext.payload (main t x y w lc))
    parent _ ⟨rfl,plain⟩ h sub
  exact WhirHonestCompleteSupply.accepted _ _ _ _ _ _ _ _ _ _ _ (by decide) safe good
    (WhirHonestCompleteConstruct.installed _ _ _ _ _ _ _ _ _ _ _ (by decide) gen)

theorem bound (plain : v.rows = 0) :
    law {u | cost pick u ≤ 2^46 ∧ Ready t x y pr v (value pick u) ∧
      ¬ Pass t x y lc pr grind base v u (value pick u)} ≤ 1 / 2^129 := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add
    (WhirHonestNativeGroupLayout.numeric t x y lc)
    (WhirHonestNativeMinePrefix.bound pick P pr 9 grind)).trans price))
  rintro u ⟨hp,h,bad⟩
  by_cases valid : WhirTableSlots.Valid (main t x y u lc) (2^39)
  · exact Or.inr (fun ok => bad (run t x y lc pr grind base v pick u _ plain hp rfl h valid ok.1 ok.2))
  · exact Or.inl valid
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMineBound
