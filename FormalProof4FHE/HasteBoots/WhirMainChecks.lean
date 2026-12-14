module
public import FormalProof4FHE.HasteBoots.WhirMainColumns
public import FormalProof4FHE.HasteBoots.WhirMainOpenings

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainChecks
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkExecution (Check Passed next split returned scalar sampled)
open WhirProofProgram (ensure ensured hash recorded each each_ok verify verified)
open WhirMainColumns (Columns Checked)
open WhirVeilWire (blocks Proof points message)
open WhirLiftCache (Groups column bound)
open WhirMultiProof (Quartic extValue)
open WhirSharedMachine (shared history)
open WhirAuxLinear (poly)
open WhirMerkleCache (cache)
open scoped Classical
noncomputable section

variable {S R : Type} {q g r : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (w : World) (pr : Digest) (fuel : ℕ) (G : Groups g r) (c : Columns G)
    (ctx root : Digest) (key : Input)

def group (i : Fin g) : Check Unit :=
  next (hash (bound (G.group i).ctx (c.desc i))) fun d =>
    ensure (d = (G.group i).commit)
      (verify (column (G.group i).ctx) (c.vals i) (c.desc i).tree 19 (blocks key) (c.paths i))

def columns : Check Unit :=
  next (each (group G c key) (List.finRange g)) fun _ =>
    verify (column ctx) c.mask root 19 (blocks key) c.aux

theorem checked (ok : Passed w (history step q start w).2 (columns G c ctx root key) ()) :
    Checked G c (cache step start q w) ctx root key := by
  obtain ⟨_,groups,mask⟩ := split ok
  refine ⟨?_,verified step start q w mask⟩
  intro i
  obtain ⟨d,hd,rest⟩ := split (each_ok w groups i (by simp))
  obtain ⟨eq,h⟩ := ensured w rest
  subst d
  exact ⟨recorded step start q w hd,verified step start q w h⟩

variable (before : Input) (tail : Fin 228 → K) (y : Proof key) (quot : Fin 227 → Quartic)

def batch : Check (Input × K) :=
  next (columns G c ctx root key) fun _ =>
  next (scalar pr fuel WhirVeilBatch.tag (before ++ message key y quot)) fun x =>
    ensure (WhirVeilBatch.Verify (poly tail) (poly (fun i => extValue (quot i))) (points key)
      (fun i => extValue (y i)) x.2) (.pure (some x))

theorem accepted {x : Input × K}
    (ok : Passed w (history step q start w).2
      (batch pr fuel G c ctx root key before tail y quot) x) :
    Checked G c (cache step start q w) ctx root key ∧
    WhirGamma.completed pr WhirVeilBatch.tag (before ++ message key y quot) x.1 x.2
      (shared w) (history step q start w).2 ∧
    WhirVeilBatch.Verify (poly tail) (poly (fun i => extValue (quot i))) (points key)
      (fun i => extValue (y i)) x.2 := by
  obtain ⟨_,cols,rest⟩ := split ok
  obtain ⟨z,h,rest⟩ := split rest
  obtain ⟨test,ret⟩ := ensured w rest
  obtain rfl := returned ret
  exact ⟨checked step start w G c ctx root key cols,sampled _ _ h,test⟩

open WhirMainInner (Readers schedule)
open WhirClassicalRounds (main13)

def third {bits : ℕ} (grind : bits = 17 ∨ bits = 18) (cfg : Readers S R q) :
    WhirMainFold.Edge S R q 13 4 9 59 bits :=
  let a := cfg.third
  let cert := main13 (2 : Fin 4)
  ⟨pr,a.r,a.plan,LiftWhirAndGkr.round7AgreementUpper 4,
    by decide,by decide,grind,cert,
    by rcases grind with rfl|rfl <;> decide +kernel,
    WhirOrdinary.all_checked.1 (2 : Fin 4),by decide +kernel,a.read,
    WhirMainInner.generator 17,WhirMainInner.half 17 (by decide) (by decide),
    a.states,a.msg,a.dst,a.pick,a.shifts⟩

theorem third_eq {bits : ℕ} (grind : bits = 17 ∨ bits = 18) (cfg : Readers S R q)
    (x : WhirOodBinding.Node 13) (y : WhirOodBinding.Node 9) :
    WhirMainFold.Connects step start q (third pr grind cfg) w x y ↔
    WhirOodBinding.Connects step start q (schedule pr grind cfg).third w x y := Iff.rfl

end
end FormalProof4FHE.HasteBoots.WhirMainChecks
