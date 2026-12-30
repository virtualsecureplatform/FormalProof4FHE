module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathStart

@[expose] public section
/-!
# Preserve the recorded node suffix through query validation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathScan

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbcMerkleEntry (Layout method raw Context Accept proceed tested top)
open HayateRustUllbcMerkleQueries (Validated)
open HayateRustUllbcMerkleCursor (Cursor)
open HayateRustUllbcHashState (digest Output Read)
open HayateRustUllbcFixedVisible (Visible visible)
open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcRelocate (address value push map_eq)
open HayateRustUllbcMirror (Mirror mirror enter)
open HayateRustUllbcStore (replace write store load_store)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcDriver (Handler Next Receipt block run invoke call answer)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcStack (Imports handler)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcNodeServices (libraryAt)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcBranchReads (present read_slot)
open HayateRustUllbcPathData (Row Rows row vector path digests Tree Valid vector_owned
  owned_value path_owned digests_owned digest_owned pointed)
open HayateRustUllbcPathPlan (Event pair single single_fields Separate Pairs Layers TreePlan parents)
open HayateRustUllbcPathOrder (Sorted Small Earlier successors ordered parents_sorted
  parents_small levels bounded distinct)
open HayateRustUllbcPathKeys (Fits faithful unique)
open HayateRustUllbcPhases (phases instructions Phase)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcNodeFields (Args)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcPathWalk (PathRun Walk Facts Copied Recorded Emits plain)
open HayateRustUllbcMerkleDepth (first)
open HayateRustUllbcMerkleEmpty (testing nonempty)
open HayateRustUllbcMerkleLengths (index_length leaf_length comparing)
open HayateRustUllbcMerkleCursor (start)
open HayateRustUllbcMerkleTests (measure continues measure_exit complete)
open HayateRustUllbcMerkleBreaks (jump18 jump28 jump37)
open HayateRustUllbcMerkleBounds (current previous)
open HayateRustUllbcMerkleRead (copied)
open HayateRustUllbcMerkleCompare (range_check has_previous order_check)
open HayateRustUllbcMerkleIteration (increment)
open HayateRustUllbcPathStart (Leads follow index_now index_prev entrance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n m d u t₀ x y z fuel depth gas ix : Nat}
    {bb : BasicBlock} {inv : Invocation} {l : Layout} {req : Request} {ans : Reply}
    {base mem post after out cur changed : Heap} {r : Next S} {s t : S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {codec : Codec} {read : Read} {addr a b : Address}
    {vs xs₀ : List Datum} {val : Datum} {rc : Option Receipt}
    {a₀ b₀ g first second root parent : Output} {aux restAux leaves : List Output}
variable {q : Tree} {e e' : Row} {xs ys rows current prev todo : Rows}
    {level height layer idx pos start seen size : Nat}
variable {ev ev' : Event} {es events more later past : List Event}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth
theorem adjacent (c : Cursor base l k mem) (valid : Validated l) (lt : k < l.ids.length)
    (seen : mem (.localSlot 22) = .bits l.ids[k])
    (ok : Accept h cleanup gas (some 23) mem s) :
    ∃ n after t, n < gas ∧ Cursor base l k after ∧ Accept h cleanup n (some 33) after t ∧
      Leads h cleanup 23 mem s 33 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,seen⟩ := has_previous c seen ran
  by_cases positive : k > 0
  · rw [ite_eq_left positive] at go
    obtain ⟨tail,l₂₃⟩ := follow ran tail go trivial (by decide)
    obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c,pos,seen⟩ := previous c positive seen ran
    obtain ⟨tail,l₂₇⟩ := follow ran tail go trivial (by decide)
    obtain ⟨_,r,h₃,ran,tail⟩ := proceed tail
    have fact := index_prev c lt pos
    obtain ⟨go,c⟩ := order_check c lt seen pos ran
    have less : l.ids[k-1]'(by omega) < l.ids[k] :=
      List.pairwise_iff_getElem.mp valid.sorted _ _ _ _ (by omega)
    rw [ite_eq_right (Nat.not_le.mpr less)] at go
    obtain ⟨tail,l₃₂⟩ := follow ran tail go fact (by decide)
    obtain ⟨n,r,h₄,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := jump37 c ran
    obtain ⟨tail,l₃₇⟩ := follow ran tail go trivial (by decide)
    exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₂₃ (l₂₇ (l₃₂ (l₃₇ w)))⟩
  rw [ite_eq_right positive] at go
  obtain ⟨tail,l₂₃⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := jump28 c ran
  obtain ⟨tail,l₂₈⟩ := follow ran tail go trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₂₃ (l₂₈ w)⟩

theorem iteration (c : Cursor base l k mem) (valid : Validated l) (lt : k < l.ids.length)
    (ok : Accept h cleanup gas (some 17) mem s) :
    ∃ n after t, n < gas ∧ Cursor base l (k+1) after ∧ Accept h cleanup n (some 14) after t ∧
      Leads h cleanup 17 mem s 14 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,pos⟩ := current c ran
  obtain ⟨tail,l₁₇⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  have fact := index_now c lt pos
  obtain ⟨go,c,seen⟩ := range_check c lt pos ran
  rw [ite_eq_right (Nat.not_le.mpr (valid.range _ (List.getElem_mem lt)))] at go
  obtain ⟨tail,l₂₀⟩ := follow ran tail go fact (by decide)
  obtain ⟨_,_,_,h₃,c,tail,l₂₃⟩ := adjacent c valid lt seen tail
  obtain ⟨n,r,h₄,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := increment c lt ran
  obtain ⟨tail,l₃₃⟩ := follow ran tail go trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₁₇ (l₂₀ (l₂₃ (l₃₃ w)))⟩
theorem scan (c : Cursor base l k mem) (valid : Validated l)
    (ok : Accept h cleanup gas (some 14) mem s) :
    ∃ n after t, Cursor base l l.ids.length after ∧ Accept h cleanup n (some 30) after t ∧
      Leads h cleanup 14 mem s 30 after t := by
  induction gas using Nat.strongRecOn generalizing k mem s with
  | ind gas ih =>
    obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
    obtain ⟨go,c,x,y⟩ := measure c ran
    obtain ⟨tail,l₁₄⟩ := follow ran tail go trivial (by decide)
    obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := continues c x y ran
    by_cases lt : k < l.ids.length
    · rw [ite_eq_left lt] at go
      obtain ⟨tail,l₁₆⟩ := follow ran tail go trivial (by decide)
      obtain ⟨n,_,_,h₃,c,tail,l₁₇⟩ := iteration c valid lt tail
      obtain ⟨_,m,t,c,tail,back⟩ := ih n (by omega) c tail
      exact ⟨_,m,t,c,tail,fun w => l₁₄ (l₁₆ (l₁₇ (back w)))⟩
    rw [ite_eq_right lt] at go
    obtain ⟨tail,l₁₆⟩ := follow ran tail go trivial (by decide)
    have eq : k = l.ids.length := Nat.le_antisymm c.bound (by omega)
    subst k
    obtain ⟨_,r,_,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := jump18 c ran
    obtain ⟨tail,l₁₈⟩ := follow ran tail go trivial (by decide)
    obtain ⟨_,r,_,ran,tail⟩ := proceed tail
    obtain ⟨go,c,x,y⟩ := measure_exit c ran
    obtain ⟨tail,l₂₁⟩ := follow ran tail go trivial (by decide)
    obtain ⟨n,r,_,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := complete c x y ran
    rw [ite_eq_right (not_not.mpr rfl)] at go
    obtain ⟨tail,l₂₅⟩ := follow ran tail go trivial (by decide)
    exact ⟨n,r.heap,r.state,c,tail,fun w => l₁₄ (l₁₆ (l₁₈ (l₂₁ (l₂₅ w))))⟩
/-- The accepted execution supplies the validation facts itself.
    Replay the prefix to retain a link back from the first Vec call. -/
theorem validated_walk (valid : q.layout.Valid base)
    (ok : Accept run₀ cleanup gas (some 0) (enter method base q.layout.args) s) :
    Validated q.layout ∧ ∃ n after t, Cursor base q.layout q.layout.ids.length after ∧
      Accept run₀ cleanup n (some 30) after t ∧
      Leads run₀ cleanup 0 (enter method base q.layout.args) s 30 after t := by
  have orig := HayateRustUllbcMerkleEntry.initial valid
  have known := (HayateRustUllbcMerkleQueries.validated (eval := eval)
    (p := HayateRustUllbcFixedServices.install codec (HayateRustUllbcNodeServices.install p))
    (orders := orders) (env := HayateRustUllbcDigestSites.separate
      (HayateRustUllbcHashState.service read) env) (depth := depth) (fuel := fuel) orig ok).1
  obtain ⟨_,_,_,ctx,tail,head⟩ := entrance orig known ok
  obtain ⟨n,after,t,c,tail,link⟩ := scan ctx known tail
  exact ⟨known,n,after,t,c,tail,fun walk => head (link walk)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathScan
