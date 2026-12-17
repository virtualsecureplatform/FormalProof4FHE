module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteAudit
public import FormalProof4FHE.HasteBoots.WhirHonestPreludePair

@[expose] public section
/-! Link both generated branch traces to the local lookup audit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePath
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude rawBefore branch verify)
open WhirAuxFork (Parent)
open WhirHonestPreludePair (Path Both par)
open WhirPreludeAudit (Returns guarded finish bind pure accepts collected)
open WhirHonestLoop (Run parts join pure_run)
open WhirGkrLink (segment)
open WhirTerminalWire (session)
open WhirForkExecution (Check)
open WhirWirePrelude (extend)
open WhirMultiplicity (Body)
noncomputable section

variable {s t : Setup} {n m k i : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude s t i k) (w : World) (path : Path mode w)
    (job : Parent → WhirTerminalMachine.Job s t n m k)

def Wired :=
  let j := job (par mode w path)
  (branch s path.start path.left).layers = segment pr fuel (session j.layout.left.data j.left) ∧
  (branch t path.start path.right).layers = segment pr fuel (session j.layout.right.data j.right)

theorem linked (ok : Both pr fuel attempts mode w path (job (par mode w path)))
    (layers : Wired pr fuel mode w path job) :
    Returns w (guarded pr fuel attempts mode job) (par mode w path,path.last.body) := by
  unfold guarded rawBefore
  refine bind.mpr ⟨_,path.initial,?_⟩
  refine bind.mpr ⟨_,ok.br.accepted,?_⟩
  refine bind.mpr ⟨_,path.second,?_⟩
  refine bind.mpr ⟨_,ok.ks.accepted,?_⟩
  refine bind.mpr ⟨path.last,(finish pr fuel attempts mode job).mpr ?_,pure.mpr rfl⟩
  exact ⟨path.finish,(accepts _ _ _ _ _ _ _).mpr ⟨layers.1,collected _ _ _ ok.br.logged⟩,
    (accepts _ _ _ _ _ _ _).mpr ⟨layers.2,collected _ _ _ ok.ks.logged⟩⟩

variable (check : Parent → Check Unit) {a : Parent} {b : Body k}

theorem longer (hit : Returns w (guarded pr fuel attempts mode job) (a,b))
    (yes : Returns w (check a) ()) :
    Returns w (guarded pr fuel attempts (extend mode check) job) (a,b) := by
  unfold guarded rawBefore at hit ⊢
  obtain ⟨⟨st,l⟩,hi,rest⟩ := bind.mp hit
  obtain ⟨x,hx,rest⟩ := bind.mp rest
  obtain ⟨r,hr,rest⟩ := bind.mp rest
  obtain ⟨y,hy,rest⟩ := bind.mp rest
  obtain ⟨o,ho,ret⟩ := bind.mp rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure.mp ret)
  obtain ⟨fin,left,right⟩ := (finish pr fuel attempts mode job).mp ho
  refine bind.mpr ⟨_,hi,bind.mpr ⟨_,hx,bind.mpr ⟨_,hr,bind.mpr ⟨_,hy,?_⟩⟩⟩⟩
  refine bind.mpr ⟨o,(finish pr fuel attempts (extend mode check) job).mpr ?_,pure.mpr rfl⟩
  exact ⟨bind.mpr ⟨_,fin,bind.mpr ⟨_,yes,pure.mpr rfl⟩⟩,left,right⟩

theorem append {xs ys : List Observation}
    (hit : Run w (rawBefore pr fuel attempts s t mode) (a,b) xs)
    (yes : Run w (check a) () ys) :
    Run w (rawBefore pr fuel attempts s t (extend mode check)) (a,b) (xs ++ ys) := by
  unfold rawBefore at hit ⊢
  obtain ⟨⟨st,l⟩,li,_,hi,rest,e1⟩ := parts hit
  obtain ⟨x,lx,_,hx,rest,e2⟩ := parts rest
  obtain ⟨r,lr,_,hr,rest,e3⟩ := parts rest
  obtain ⟨y,ly,_,hy,rest,e4⟩ := parts rest
  obtain ⟨o,lo,_,ho,ret,e5⟩ := parts rest
  obtain ⟨eq,e6⟩ := WhirHonestLoop.done ret
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [e1,e2,e3,e4,e5,e6]
  have fin := join (f := fun last => WhirForkExecution.next
      (check (WhirLookupRegistration.parent s t st l r last)) (fun _ => .pure (some last)))
    ho (join yes (pure_run w o))
  simp only [List.append_nil,List.append_assoc]
  refine join hi (join hx (join hr (join hy ?_)))
  rw [← List.append_nil (lo ++ ys)]
  simp only [List.append_nil] at fin
  exact join fin (pure_run _ _)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePath
