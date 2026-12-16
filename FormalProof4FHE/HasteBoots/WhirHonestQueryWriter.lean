module
public import FormalProof4FHE.HasteBoots.WhirHonestStableRows
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestReaderTape

@[expose] public section
/-! The two input chains may differ from those now in the package.
Only the successful checked run must produce the installed chains. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryWriter
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestRegistryPlacement (Within selected)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments Valid install)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestStageRegistry (entry Ready exact_entry)
open WhirHonestProducerPair (output)
open WhirHonestGuardedProducer (checked recipe_run)
open WhirHonestCheckedRoutes (test routes)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirHonestLocalReader (Pair linked)
open WhirHonestPackageSampler (left right)
open WhirHonestRegistryWriter (Sources)
open WhirHonestAdaptiveRisk (Success placed)
open WhirHonestAdaptivePlan (Packet)
open WhirHonestCompiledFields (br ks)
open WhirHonestPostReplay (Small)
open WhirHonestHeader (complete draws)
open WhirGoldFour (K)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k) (w : World)

def Produced := ∃ b d r s obs,
  Run w (checked u.base.d u.base.fuel u.base.attempts u.aux x h
    (commitments u x w aux l) b d) (output x r s) obs

def packet : Packet u :=
  ⟨key aux l u w,h,x,some (entry u.base.d u.base.fuel u.aux w x)⟩

variable (first : FirstOnly l) (sep : Separate l)
    (route : test u.base = true) (src : Sources u x)
    (rows : WhirHonestSeedRows.test u x = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (pair : Pair u (entry u.base.d u.base.fuel u.aux w x))
    (ready : Ready u.base.d u.base.fuel u.aux w x)
    (prod : Produced aux l u x h w)

include first sep route src result pair ready prod

theorem validStable (rows : WhirHonestStableRows.test u x (key aux l u w) = true)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w x)) :
    let pkg := entry u.base.d u.base.fuel u.aux w x
    let f := updated aux l u w pkg room
    ∃ r s, Valid f x w aux l h r s := by
  intro pkg f
  let p := parent f x w aux l h.header
  have eq : packets f.base.reg p = pkg := selected u _ pkg room p
    (WhirHonestRegistryReplay.selected aux l u w pkg room x first h.header)
  have template : WhirHonestBaseCircuit.Template (assignment f) p := by
    apply WhirHonestStableRows.placed f x p w eq
    rw [WhirHonestRegistryReplay.selected aux l u w pkg room x first h.header]
    exact rows
  obtain ⟨log,sampled⟩ := (exact_entry _ _ _ _ _).mpr ready
  have run : Run w (sample f x) (packets f.base.reg p) log := by
    rw [eq]
    exact sampled
  have link := linked w f x run
  rw [eq] at link
  obtain ⟨b,d,r,s,obs,success⟩ := prod
  have same := WhirHonestRegistryReplay.replay aux l u w pkg room x sep h b d
  have replay := (congrArg (fun prog => Run w prog (output x r s) obs) same).mpr success
  obtain ⟨raw,safe⟩ := (recipe_run _ _ _ _ _ _ _ b d).mp replay
  refine ⟨r,s,template,result,⟨b,d,obs,raw⟩,routes x route,⟨log,run⟩,link.mpr pair,?_⟩
  obtain ⟨bl,dr,lb,rd,bs,ds⟩ := src
  obtain ⟨br,ks⟩ := WhirHonestEncodedPackage.compatible f.base.d f.base.fuel f.aux x
    bl dr lb rd bs ds run
  refine ⟨br,ks,?_,?_⟩
  · unfold WhirHonestPrelude.job
    rw [eq]
    exact safe.1
  · unfold WhirHonestPrelude.job
    rw [eq]
    exact safe.2

def Completed (v : ℕ → K) :=
  ∃ room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w x),
    let f := updated aux l u w _ room
    ∃ ns, Small g 267 ns ∧ complete aux l w (compiled (install f x w aux l h)) h.header
      f.aux (br f (left x)) (ks f (right x)) v ns

theorem finishStable (rows : WhirHonestStableRows.test u x (key aux l u w) = true)
    (space : Within u (key aux l u w) x.base) (v : ℕ → K)
    (ok : Success aux l u v (packet aux l u x h w) w) :
    Completed aux l u x h w v := by
  let p := packet aux l u x h w
  let pkg := entry u.base.d u.base.fuel u.aux w x
  have room : Within u p.root pkg := ⟨space.row,space.gate⟩
  have eq : placed u p = ⟨pkg,room⟩ := by
    unfold placed
    exact dite_eq_left room
  let drawsFor (t : {z // Within u p.root z}) :=
    let f := WhirHonestRegistryPlacement.install u p.root t.1 t.2
    ∃ ns, Small g 267 ns ∧ draws aux l w (compiled f) h.header
      u.aux (br f (left x)) (ks f (right x)) v ns
  obtain ⟨ns,small,draw⟩ := Eq.mp (congrArg drawsFor eq) ok
  obtain ⟨r,s,proof⟩ := validStable aux l u x h w first sep route src result pair ready prod rows room
  let f := updated aux l u w pkg room
  refine ⟨room,ns,small,(WhirHonestCompiledWriter.grouped f x w aux l h r s v ns
    (early first) proof).mpr ⟨draw,?_⟩⟩
  exact WhirHonestClean.clean l first aux _ _ _ _ w

include rows

theorem valid (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w x)) :
    let pkg := entry u.base.d u.base.fuel u.aux w x
    let f := updated aux l u w pkg room
    ∃ r s, Valid f x w aux l h r s := by
  exact validStable aux l u x h w first sep route src result pair ready prod
    (WhirHonestStableRows.previous u x _ rows) room

theorem finish (space : Within u (key aux l u w) x.base) (v : ℕ → K)
    (ok : Success aux l u v (packet aux l u x h w) w) :
    Completed aux l u x h w v := by
  exact finishStable aux l u x h w first sep route src result pair ready prod
    (WhirHonestStableRows.previous u x _ rows) space v ok

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryWriter
