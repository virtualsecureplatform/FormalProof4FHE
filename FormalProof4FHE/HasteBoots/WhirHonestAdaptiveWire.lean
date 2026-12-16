module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveState

@[expose] public section
/-! Recover the selection and local prelude guarantee of the compiled wire program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveWire
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirTableInput (groups payload)
open WhirRootRegistration (packets)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePBS (verified)
open WhirLiftFreeze (Source)
open WhirTerminalMachine (Logged of_link)
open WhirLiftTerminal (jobs)
open WhirHonestQueryState (decode)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section


variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)

def wire : Selection c.br c.ks c.index c.n c.m c.k :=
  let _ := c.nz
  let check := WhirWireAudit.checks c.l c.z c.pow18 c.d c.budget c.fuel c.reg
    (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
    (payload c.left c.rl hl) (payload c.right c.rr hr)
  ⟨c.fuel,c.attempts,WhirWirePrelude.localMode c.d c.fuel c.attempts c.mode check c.l c.z
    (packets c.reg),WhirStageReader.stages c.l c.z (packets c.reg)⟩

theorem exact_program :
    let _ := c.nz
    let s := wire c hl hr
    WhirCausalVerifier.program c.pow18 c.d c.budget s.fuel s.attempts s.mode s.stages c.ctx =
      WhirWireAudit.prog c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode c.reg c.ctx
        (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
        (payload c.left c.rl hl) (payload c.right c.rr hr) := rfl

theorem logged :
    let s := wire c hl hr
    Logged c.d s.fuel s.attempts s.mode (jobs s.stages) := by
  intro s
  apply of_link
  exact WhirLocalMachine.linked _ _ _ _ _

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestQuerySchedule (Job)
open WhirHonestQueryState (finish)
open WhirHonestQueryPhases (read)

def pick (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    Selection u.base.br u.base.ks u.base.index u.base.n u.base.m u.base.k :=
  wire (WhirFixedAssignment.compiled (finish u z rs)) posL posR

theorem aligned (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    let s := pick u posL posR z rs
    Logged u.base.d s.fuel s.attempts s.mode (jobs s.stages) :=
  logged (WhirFixedAssignment.compiled (finish u z rs)) posL posR

def select (x : State) : Selection u.base.br u.base.ks u.base.index u.base.n u.base.m u.base.k :=
  pick u posL posR (read u recipes space fields x.1) x.2

variable {gl gr rl rr : ℕ}
    (left : Source u.base.br gl rl 18 228 19 1) (right : Source u.base.ks gr rr 18 228 19 1)

theorem state (hq : u.base.budget ≤ 2^46) (hn : u.base.budget * u.base.n ≤ 2^140)
    (hL : gl ≤ 2^64) (hR : gr ≤ 2^64) :
    let _ := u.base.nz
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      verified u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
        (select u recipes space fields posL posR) left right w := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := WhirHonestAdaptivePBS.joint u.base.pow18 u.base.d u.base.ctx u.base.budget _
    (select u recipes space fields posL posR) left right
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  refine ⟨e,(add_le_add se le_rfl).trans
    (WhirHonestAdaptiveState.reserve u.base.pow18 _ hq hn hL hR),?_⟩
  intro w out
  apply he w out
  left
  let x := WhirGroundQueries.answer (collectState u recipes space aux l fields) w
  exact aligned u posL posR (read u recipes space fields x.1) x.2

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveWire
