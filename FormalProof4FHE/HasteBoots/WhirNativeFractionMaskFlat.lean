module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskFlat

open WhirGoldFour (K)
open WhirOtp (Terms Memory block eval joined pad scaled wire rowPad eval_wire
  eval_scaled eval_joined eval_block)
open WhirStageWeights (eval_append Fits usable)
open WhirNativeFractionAuxTop (limb)
open WhirStageExecution (Trace)
open WhirStageReader (Spec Message Package check)
open WhirStageAllocation (leftSlot rightSlot)
open WhirStageWire (claim rows crosses)
open WhirNativeFractionAuxStage (masks)
open WhirNativeFractionAuxSplit (term)
noncomputable section

variable {p r : ℕ} (a : Memory) (z g : K) (off : ℕ)

open WhirNativeFractionMaskRows (Flat basisRow)
open WhirStageReader (resize Branch)
open WhirHonestWorldReader (reader)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirHonestNativeBook (Allocation cfg)
open WhirStageRows (Query)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
variable {q n m : ℕ} {s : Setup} {d : Data s} {c : Chain s n m} {t : Spec p r}

theorem resized (e : p = q) (h : Flat t off) : Flat (resize t e) off := by
  subst q
  exact h

theorem sampled (pr : Digest) (fuel : ℕ) (w : World) (h : Flat t off) :
    Flat (reader t pr fuel w) off := ⟨h.endAt,h.single,h.lanes⟩

theorem retarget {t : Spec d.shape.extra r} (b : Branch c d t) (fresh : Chain s n m)
    (h : Flat t off) : Flat (WhirHonestRequery.spec b fresh) off := by
  refine ⟨h.endAt,h.single,?_⟩
  intro v x g i j
  refine Eq.trans ?_ (h.lanes v x g i j)
  simp only [WhirHonestRequery.spec,claim]
  cases (t.book.parts j).route i <;> rfl

theorem allocation (u : Allocation r) (q : Query 0) : Flat (cfg u q) u.off := by
  refine ⟨?_,rfl,?_⟩
  · change u.off+r*4 = _
    rw [Nat.mul_comm]
  intro v x g i j
  change joined _ = _
  unfold basisRow
  apply congrArg joined
  funext e
  rw [Nat.mul_comm 4 i.val]
  fin_cases e <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskFlat
