module
public import FormalProof4FHE.HasteBoots.WhirGkrLayer
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrExecution
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrLayout (Index Layer Chain Checks)
open WhirGateWire (Four four ordinal values)
open WhirGateSteps (boolean horner)
open WhirMultiProof (array)
open WhirGateLoop (Loop receipt order)
open WhirForkExecution (Check Passed Step next scalar loop loop_ok sampled prior returned)
open WhirSharedMachine (shared)
open WhirGamma (completed)
noncomputable section

def alphaTag := utf8 "LogUp-GKR layer batch alpha"
def polyTag := utf8 "LogUp-GKR sumcheck poly v1"
def rhoTag := utf8 "LogUp-GKR sumcheck rho"
def childTag := utf8 "LogUp-GKR hvzk child evals v1"
def muTag := utf8 "LogUp-GKR layer fold mu"
def masksTag := utf8 "LogUp-GKR hvzk layer masks offset v1"
def zkTag := utf8 "LogUp-GKR HyperPlonk ZK mask rho"

variable {s : Setup}
structure Wire (s : Setup) (k : ℕ) where
  poly : Fin k → Four
  children : Row s → Four

abbrev Wires (s : Setup) := (j : Index s) → Wire s (j.val+1)

variable (pr : Digest) (fuel : ℕ) (wire : Wires s) (j : Index s)
def step (i : Fin (j.val+1)) : Step :=
  let p := (wire j).poly i
  ⟨TranscriptFrame.encode ⟨1,polyTag,ordinal (j.val+1) ++ ordinal i.val ++ four p⟩,
    fun c => boolean (values p) = c,horner (values p)⟩

def frame := TranscriptFrame.encode ⟨1,childTag,
  ordinal (j.val+1) ++ ordinal (WhirLookupLayout.slots s.keys) ++ array four (wire j).children⟩

def layer (pre : Input) : Check (Input × Layer s (j.val+1)) :=
  next (scalar pr fuel alphaTag pre) fun alpha =>
  next (loop pr fuel rhoTag _ (step wire j) alpha.1 (boolean (values ((wire j).poly 0)))) fun series =>
  next (scalar pr fuel muTag (series.post ++ frame wire j)) fun mu =>
  .pure (some (mu.1,⟨alpha.2,fun i => values ((wire j).poly i),series.xs,(wire j).children,mu.2⟩))

variable {w : World} {log : List Observation} {pre post : Input}

structure Trace (w : World) (log : List Observation) (pre post : Input)
    (l : Layer s (j.val+1)) (states : ℕ → Input) : Prop where
  alpha : completed pr alphaTag pre (states 0) l.alpha (shared w) log
  draws : Loop pr w log rhoTag states (fun i => (step wire j i).extra) l.rho
  fold : completed pr muTag (states (j.val+1) ++ frame wire j) post l.mu (shared w) log
  children : l.children = (wire j).children
  cubics : l.poly = (fun i => values ((wire j).poly i))
  checks : ∀ i, boolean (l.poly i) = prior (step wire j) l.rho (boolean (l.poly 0)) i

theorem traced {l : Layer s (j.val+1)}
    (ok : Passed w log (layer pr fuel wire j pre) (post,l)) :
    pre <+: post ∧ ∃ states, Trace pr wire j w log pre post l states := by
  obtain ⟨alpha,ha,h⟩ := WhirForkExecution.split ok
  obtain ⟨series,hs,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨last,mu⟩,hm,h⟩ := WhirForkExecution.split h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned h)
  obtain ⟨⟨states,first,endPath,run⟩,checks⟩ := loop_ok pr fuel hs
  have a := sampled pr fuel ha
  have b := sampled pr fuel hm
  have path := order run (Nat.zero_le _) le_rfl
  rw [first,endPath] at path
  refine ⟨(receipt a).2.trans (path.trans ((List.prefix_append _ _).trans (receipt b).2)),
    states,⟨?_,run,?_,rfl,rfl,checks⟩⟩
  · rw [first]; exact a
  · rw [endPath]; exact b

theorem recurrence {n m : ℕ} (c : Chain s n m) {states : ℕ → Input}
    (t : Trace pr wire j w log pre post (c.layers j) states) : Checks c j := by
  intro i
  rw [t.checks i,prior]
  split
  next h => rw [h,WhirGkrLayout.claim]
  next h =>
    let u : Fin (j.val+1) := ⟨i.val-1,by omega⟩
    have hi : i.val = u.val+1 := by simp [u]; omega
    conv => rhs; rw [hi,WhirGkrLayout.transition,t.cubics]
    rfl


abbrev Layers (s : Setup) := (j : Index s) → Layer s (j.val+1)
def run : List (Index s) → Input → Check (Input × Layers s)
  | [], xs => .pure (some (xs,fun i => ⟨0,fun _ _ => 0,fun _ => 0,(wire i).children,0⟩))
  | i :: is, xs =>
    next (layer pr fuel wire i xs) fun l =>
    next (run is l.1) fun tail =>
    .pure (some (tail.1,Function.update tail.2 i l.2))

theorem series {ls : Layers s} (is : List (Index s))
    (ok : Passed w log (run pr fuel wire is pre) (post,ls)) :
    pre <+: post ∧ ∀ i ∈ is, ∃ xs ys states, pre <+: xs ∧ ys <+: post ∧
      Trace pr wire i w log xs ys (ls i) states := by
  induction is generalizing pre ls with
  | nil =>
    rw [run] at ok
    have eq := (Prod.mk.inj (returned ok)).1
    exact ⟨eq ▸ List.prefix_refl _,fun i h => False.elim (List.not_mem_nil h)⟩
  | cons i is ih =>
    rw [run] at ok
    obtain ⟨⟨ys,l⟩,h,rest⟩ := WhirForkExecution.split ok
    obtain ⟨⟨zs,tail⟩,h',last⟩ := WhirForkExecution.split rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned last)
    obtain ⟨sub,st,t⟩ := traced pr fuel wire i h
    obtain ⟨le,more⟩ := ih h'
    refine ⟨sub.trans le,?_⟩
    intro r mem
    by_cases eq : r = i
    · subst r
      rw [Function.update_self]
      exact ⟨pre,ys,st,List.prefix_refl _,le,t⟩
    rw [Function.update_of_ne eq]
    obtain ⟨xs,ts,u,first,second,tr⟩ := more r ((List.mem_cons.mp mem).resolve_left eq)
    exact ⟨xs,ts,u,sub.trans first,second,tr⟩

structure Draws (s : Setup) where
  mu : K
  zk : K
  layers : Layers s

def maskFrame (s : Setup) := TranscriptFrame.encode
  ⟨1,masksTag,ordinal (s.off + WhirLookupLayout.length s.keys + 4)⟩

def execute (xs : Input) : Check (Input × Draws s) :=
  next (scalar pr fuel muTag xs) fun first =>
  next (scalar pr fuel zkTag (first.1 ++ maskFrame s)) fun zk =>
  next (run pr fuel wire (List.finRange s.layers) zk.1) fun tail =>
  .pure (some (tail.1,⟨first.2,zk.2,tail.2⟩))

structure Observed (w : World) (log : List Observation) (pre post : Input) (ds : Draws s)
    (xs ys : Input) : Prop where
  first : completed pr muTag pre xs ds.mu (shared w) log
  zk : completed pr zkTag (xs ++ maskFrame s) ys ds.zk (shared w) log
  layers : ∀ i, ∃ u v states, ys <+: u ∧ v <+: post ∧ Trace pr wire i w log u v (ds.layers i) states

theorem executed {ds : Draws s} (ok : Passed w log (execute pr fuel wire pre) (post,ds)) :
    pre <+: post ∧ ∃ xs ys, Observed pr wire w log pre post ds xs ys := by
  obtain ⟨x,h,ok⟩ := WhirForkExecution.split ok
  obtain ⟨y,k,ok⟩ := WhirForkExecution.split ok
  obtain ⟨⟨z,ls⟩,hz,last⟩ := WhirForkExecution.split ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned last)
  obtain ⟨sub,all⟩ := series pr fuel wire _ hz
  have mu := sampled pr fuel h
  have zk := sampled pr fuel k
  exact ⟨(receipt mu).2.trans ((List.prefix_append _ _).trans ((receipt zk).2.trans sub)),
    x.1,y.1,⟨mu,zk,fun i => all i (List.mem_finRange i)⟩⟩

def draws {n m : ℕ} (c : Chain s n m) : Draws s := ⟨c.mu,c.zk,c.layers⟩

theorem checked {n m : ℕ} (c : Chain s n m)
    (ok : Passed w log (execute pr fuel wire pre) (post,draws c)) :
    ∀ i, Checks c i := by
  obtain ⟨_,_,_,t⟩ := executed pr fuel wire ok
  intro i
  obtain ⟨_,_,_,_,_,h⟩ := t.layers i
  exact recurrence pr wire i c h

end
end FormalProof4FHE.HasteBoots.WhirGkrExecution
