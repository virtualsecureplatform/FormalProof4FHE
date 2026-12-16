module
public import FormalProof4FHE.HasteBoots.WhirHonestWireExtend
public import FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireIndex
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirFixedAssignment (Fixed compiled)
open WhirMainInner (Round Readers)
open WhirHonestAdaptiveWire (wire select)
open WhirHonestWireBinding (primary)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
noncomputable section

variable (q : ℕ)
def round {S R : Type} {t b k d : ℕ} (a : Round S R t b k d) : Round S R q b k d :=
  ⟨a.toReader,a.dst,fun i => a.pick ⟨min i.val t, Nat.lt_succ_of_le (min_le_right _ _)⟩,a.shifts⟩

def readers {S R : Type} {t : ℕ} (a : Readers S R t) : Readers S R q :=
  ⟨round q a.first,round q a.second,round q a.third,a.last,
    fun i => a.pick ⟨min i.val t, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

def changeCase (c : Case) : Case :=
  { c with budget := q, x := readers q c.x, y := readers q c.y }

def changeFixed (u : Fixed) : Fixed := { u with base := changeCase q u.base }

theorem sameWire (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) :
    wire (changeCase q c) hl hr = wire c hl hr := by rfl

theorem samePrimary (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) :
    primary (changeCase q c) hl hr = primary c hl hr := by
  let _ := c.nz
  unfold primary
  dsimp only
  rw [sameWire]
  exact WhirHonestOuterRun.reindex (k := c.k) c.pow18 c.d c.ctx q c.budget _

open WhirHonestAdaptivePlan (value)
open WhirHonestOuterRun (raw)

theorem accepted (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (le : c.budget ≤ q)
    (w : World) (v : WhirForkVerifier.Result c.k) (ok : value (raw c) w = some v) :
    value (raw (changeCase q c)) w = some v := by
  let _ := c.nz
  obtain ⟨a,p,o⟩ := v
  obtain ⟨_,_,_,left,right⟩ := (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w _).mp ok
  obtain ⟨hit,bound⟩ := WhirHonestWireBinding.localCheck c hl hr w a p o ok
  obtain ⟨done,eq⟩ := WhirHonestWireExtend.extend (k := c.k) w _ _ _ le (samePrimary q c hl hr) hit
  apply WhirHonestWireExtend.accept (changeCase q c) hl hr w a p o left right done
  unfold WhirHonestFoldWire.Bound
  unfold WhirHonestFoldWire.Bound at bound
  rw [← eq] at bound
  exact bound

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

include space in
theorem room (r : Digest) : Within (changeFixed q u) r (recipes r).base :=
  ⟨(space r).row,(space r).gate⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWireIndex
