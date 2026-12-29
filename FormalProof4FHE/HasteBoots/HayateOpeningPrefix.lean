module
public import FormalProof4FHE.HasteBoots.HayateWhirPrefix
public import FormalProof4FHE.HasteBoots.HayateStage

@[expose] public section
/-!
# Data before the DEEP points, row compression and shared eta

Neither DEEP point uses its future reply. Both replies are fixed at
the start of the row fold. For the plain opening, the ordered row
claims and received word are already fixed when sampling eta. In
either case only the current part of the scalar WHIR proof is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningPrefix

open HayateGuide (Guide)
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateQuantumFold (scalar)
open HayateBundles (Matrix)
open HayateScript (Script)
open HayateCandidates (Row)
open HayateWhirScript (Proof)
open HayateOpeningScript (Replies data lifted plain)
open HayateFront (main mainTail key keyTail)
open HayateRowScript (Coins)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirAgreement (mix)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {r g : ℕ} (prof : Protocol16BlowupProfile)

structure Claims (n r : ℕ) where
  ys : Matrix n r
  weights : Row
  values : Fin r → K

structure Plain (prof : Protocol16BlowupProfile) (g : ℕ) where
  input : Claims (HayateKey.size prof) (26*g+13)
  y : K
  rest : Proof 11 keyTail

def eta (small : g ≤ 1024) (v : Claims (HayateKey.size prof) (26*g+13)) :=
  Script.wide (HayateKey.test prof v.ys v.weights v.values small)

def switching (small : g ≤ 1024) : Guide (fun z : Plain prof g =>
    (plain prof small z.input.ys (key prof z.y z.rest)).program z.input.weights z.input.values) := by
  let start := (Guide.whole (eta prof small)).pull (Plain.input (prof := prof))
  refine start.bind _ ?_
  exact HayateWhirPrefix.guide.pull (fun z : Plain prof g × Tape =>
    ((key prof z.1.y z.1.rest).proof (HayateKey.params prof)
      (WhirEtaAgreement.batch z.1.input.ys (scalar z.2)),
      HayateKey.combined z.1.input.weights z.1.input.values (scalar z.2)))

structure Lift (prof : Protocol16BlowupProfile) (r : ℕ) where
  input : Claims (HayatePcs.mainSize prof) r
  replies : Replies r
  y : K
  rest : Proof 18 mainTail

abbrev Rows (prof : Protocol16BlowupProfile) (r : ℕ) :=
  Claims (HayatePcs.mainSize prof) r × Replies r × Tape × Tape

def rows (v : Rows prof r) :=
  let u := data v.1.weights v.1.values v.2.1 v.2.2.1 v.2.2.2
  HayateRowScript.program (HayatePcs.mainCode prof) v.1.ys (u.gaps 18)
    (Nat.pow_le_pow_right (by decide) (HayatePcs.params prof).width)

def rotation : Guide (fun z : Lift prof r =>
    ((lifted (HayatePcs.params prof) z.input.ys z.replies (main prof z.y z.rest)) :
      HayateOpeningScript.Opening (HayatePcs.mainCode prof) z.input.ys
        (HayateStage.mainBill r)).program z.input.weights z.input.values) := by
  let point := Guide.whole (fun ys : Matrix (HayatePcs.mainSize prof) r =>
    HayateRowScript.point (HayatePcs.mainCode prof) ys le_rfl)
  let g := (Guide.whole (rows (r := r) prof)).pull (fun z : (Lift prof r × Tape) × Tape =>
    (z.1.1.input,z.1.1.replies,z.1.2,z.2))
  refine (point.pull (fun z : Lift prof r => z.input.ys)).bind _ ?_
  refine (point.pull (fun z : Lift prof r × Tape => z.1.input.ys)).bind _ ?_
  refine g.bind _ ?_
  exact HayateWhirPrefix.guide.pull (fun z : ((Lift prof r × Tape) × Tape) × Coins r =>
    let p := z.1.1.1
    let u := data p.input.weights p.input.values p.replies z.1.1.2 z.1.2
    ((main prof p.y p.rest).proof (HayatePcs.params prof) (mix p.input.ys (scalar ∘ z.2.raw)),
      u.combined 18 (scalar ∘ z.2.raw) (scalar z.2.g) (scalar z.2.h)))

end
end FormalProof4FHE.HasteBoots.HayateOpeningPrefix
