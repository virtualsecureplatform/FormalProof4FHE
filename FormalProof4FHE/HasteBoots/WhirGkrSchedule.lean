module
public import FormalProof4FHE.HasteBoots.WhirGkrMemory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrExecution (Wires step frame Trace Layers run draws execute alphaTag muTag rhoTag zkTag
  polyTag childTag maskFrame)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirGkrLayout (Index Chain)
open WhirGateWire (ordinal four four_size scalar scalar_size)
open WhirMultiProof (array_len)
open WhirForkExecution (Passed returned sampled)
open WhirGateLoop (receipt stride_pos)
open WhirRowReplay (stride)
open WhirSharedMachine (shared)
open WhirGamma (completed)
noncomputable section

variable {s : Setup} {n m : ℕ} (pr : Digest) (fuel : ℕ) (wire : Wires s)

def polySize (j i : ℕ) :=
  17 + polyTag.length + ((ordinal (j+1)).length + (ordinal i).length + 132)

def childSize (s : Setup) (j : ℕ) :=
  17 + childTag.length + ((ordinal (j+1)).length + (ordinal (slots s.keys)).length + slots s.keys * 132)

theorem poly (j : Index s) (i : Fin (j.val+1)) :
    (step wire j i).extra.length = polySize j.val i.val := by
  simp only [step,TranscriptFrame.encode_length,List.length_append,four_size,polySize]

theorem children (j : Index s) :
    (frame wire j).length = childSize s j.val := by
  simp only [frame,TranscriptFrame.encode_length,List.length_append,array_len four four_size,childSize]

def state (l j : ℕ) : ℕ → ℕ
  | 0 => l + stride pr alphaTag
  | i+1 => state l j i + polySize j i + stride pr rhoTag

def foldAt (s : Setup) (l j : ℕ) := state pr l j (j+1) + childSize s j
def maskAt (base : ℕ) (s : Setup) := base + stride pr muTag + (maskFrame s).length

/-- base is the length immediately after the top message. -/
def beginAt (s : Setup) (base : ℕ) : ℕ → ℕ
  | 0 => maskAt pr base s + stride pr zkTag
  | j+1 => foldAt pr s (beginAt s base j) j + stride pr muTag

def rhoAt (s : Setup) (base j i : ℕ) :=
  state pr (beginAt pr s base j) j i + polySize j i

def muAt (s : Setup) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => foldAt pr s (beginAt pr s base j) j

variable {w : World} {log : List Observation} {pre post : Input}

theorem sizes (j : Index s) {l : WhirGkrLayout.Layer s (j.val+1)} {states : ℕ → Input}
    (t : Trace pr wire j w log pre post l states) :
    (∀ i ≤ j.val+1, (states i).length = state pr pre.length j.val i) ∧
      post.length = foldAt pr s pre.length j.val + stride pr muTag := by
  have all (i : ℕ) (h : i ≤ j.val+1) : (states i).length = state pr pre.length j.val i := by
    induction i with
    | zero => exact (receipt t.alpha).1
    | succ i ih =>
      have e := (receipt (t.draws ⟨i,h⟩)).1
      rw [List.length_append,poly] at e
      rw [state,← ih (by omega)]
      exact e
  refine ⟨all,?_⟩
  rw [(receipt t.fold).1,List.length_append,children,all _ le_rfl,foldAt]

def Ordered (l : ℕ) (is : List (Index s)) :=
  ∀ (i : ℕ) (h : i < is.length), (is[i]).val = l+i

theorem series (base l : ℕ) {ls : Layers s} (is : List (Index s))
    (ord : Ordered l is) (len : pre.length = beginAt pr s base l)
    (ok : Passed w log (run pr fuel wire is pre) (post,ls)) :
    pre <+: post ∧ ∀ i ∈ is, ∃ xs ys states, pre <+: xs ∧ ys <+: post ∧
      xs.length = beginAt pr s base i.val ∧ Trace pr wire i w log xs ys (ls i) states := by
  induction is generalizing pre ls l with
  | nil =>
    rw [run] at ok
    have eq := (Prod.mk.inj (returned ok)).1
    exact ⟨eq ▸ List.prefix_refl _,fun i h => False.elim (List.not_mem_nil h)⟩
  | cons i is ih =>
    have first : i.val = l := ord 0 (by simp)
    have tail : Ordered (l+1) is := by
      intro j h
      have eq := ord (j+1) (by simpa using h)
      simp only [List.getElem_cons_succ] at eq
      omega
    rw [run] at ok
    obtain ⟨⟨ys,layer⟩,h,rest⟩ := WhirForkExecution.split ok
    obtain ⟨⟨zs,next⟩,h',last⟩ := WhirForkExecution.split rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned last)
    obtain ⟨sub,st,t⟩ := WhirGkrExecution.traced pr fuel wire i h
    have len' := (sizes pr wire i t).2
    rw [first,len] at len'
    obtain ⟨le,more⟩ := ih _ tail len' h'
    refine ⟨sub.trans le,?_⟩
    intro r mem
    by_cases eq : r = i
    · subst r
      rw [Function.update_self]
      exact ⟨pre,ys,st,List.prefix_refl _,le,first.symm ▸ len,t⟩
    rw [Function.update_of_ne eq]
    obtain ⟨xs,ts,u,start,finish,size,tr⟩ := more r ((List.mem_cons.mp mem).resolve_left eq)
    exact ⟨xs,ts,u,sub.trans start,finish,size,tr⟩


def At (w : World) (log : List Observation) (pre post tag : Input) (pos : ℕ) (z : K) :=
  ∃ xs ys, pre <+: xs ∧ ys <+: post ∧ xs.length = pos ∧
    completed pr tag xs ys z (shared w) log

open WhirGateWire (readFour chunk tailBytes message)
def childrenAt (s : Setup) (xs : Input) (i : WhirTopFraction.Row s) :=
  readFour (chunk 132 i.val (tailBytes (slots s.keys * 132) xs))

theorem readChildren (j : Index s) (xs : Input) :
    childrenAt s (xs ++ frame wire j) = (wire j).children := by
  have h := WhirGateWire.payload xs childTag
    (ordinal (j.val+1) ++ ordinal (slots s.keys)) (WhirMultiProof.array four (wire j).children)
  rw [array_len four four_size] at h
  funext i
  simp only [childrenAt,frame,h,WhirGateWire.chunk_array four four_size,WhirGateWire.read_four]

theorem readPoly (j : Index s) (i : Fin (j.val+1)) (xs : Input) :
    message (xs ++ (step wire j i).extra) = WhirGateWire.values ((wire j).poly i) := by
  have h := WhirGateWire.payload xs polyTag (ordinal (j.val+1) ++ ordinal i.val)
    (four ((wire j).poly i))
  rw [four_size] at h
  rw [message,step]
  exact congrArg (fun y => WhirGateWire.values (readFour y)) h |>.trans
    (by rw [WhirGateWire.read_four])

structure Timeline (w : World) (log : List Observation) (pre post : Input) (c : Chain s n m) : Prop where
  first : At pr w log pre post muTag pre.length c.mu
  mask : At pr w log pre post zkTag (maskAt pr pre.length s) c.zk
  alpha : ∀ j : Index s, At pr w log pre post alphaTag (beginAt pr s pre.length j.val) (c.layers j).alpha
  mu : ∀ j : Index s, At pr w log pre post muTag (muAt pr s pre.length (j.val+1)) (c.layers j).mu
  rho : ∀ (j : Index s) (i : Fin (j.val+1)), At pr w log pre post rhoTag (rhoAt pr s pre.length j.val i.val) ((c.layers j).rho i)
  children : ∀ j : Index s, childrenAt s (post.take (muAt pr s pre.length (j.val+1))) = (c.layers j).children
  poly : ∀ (j : Index s) (i : Fin (j.val+1)), message (post.take (rhoAt pr s pre.length j.val i.val)) = (c.layers j).poly i

theorem take {xs ys : Input} (h : xs <+: ys) : ys.take xs.length = xs := by
  obtain ⟨r,rfl⟩ := h
  exact List.take_left

theorem timeline (c : Chain s n m)
    (ok : Passed w log (execute pr fuel wire pre) (post,draws c)) : Timeline pr w log pre post c := by
  obtain ⟨x,h,ok⟩ := WhirForkExecution.split ok
  obtain ⟨y,k,ok⟩ := WhirForkExecution.split ok
  obtain ⟨⟨z,ls⟩,hz,last⟩ := WhirForkExecution.split ok
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (returned last)
  have lsEq : ls = c.layers := congrArg WhirGkrExecution.Draws.layers eq
  subst ls
  have a := sampled pr fuel h
  have b := sampled pr fuel k
  have maskLen : (x.1 ++ maskFrame s).length = maskAt pr pre.length s := by
    rw [List.length_append,(receipt a).1,maskAt]
  have len : y.1.length = beginAt pr s pre.length 0 := by
    rw [(receipt b).1,maskLen,beginAt]
  obtain ⟨sub,all⟩ := series pr fuel wire pre.length 0 (List.finRange s.layers)
    (by intro i hi; simp) len hz
  have toMask := (receipt a).2.trans (List.prefix_append _ (maskFrame s))
  have start := toMask.trans (receipt b).2
  have part (j : Index s) := all j (List.mem_finRange j)
  refine ⟨⟨_,_,List.prefix_refl _,(List.prefix_append _ _).trans ((receipt b).2.trans sub),rfl,?_⟩,
    ⟨_,_,toMask,sub,maskLen,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [← show x.2 = c.mu from congrArg WhirGkrExecution.Draws.mu eq]; exact a
  · rw [← show y.2 = c.zk from congrArg WhirGkrExecution.Draws.zk eq]; exact b
  all_goals
    intro j
    obtain ⟨u,v,states,head,tail,size,t⟩ := part j
    have l := (sizes pr wire j t).1
    have f := (receipt t.fold).2.trans tail
    have p := (start.trans head).trans (receipt t.alpha).2
    have allStates := (WhirGateLoop.order t.draws (Nat.zero_le _) le_rfl)
    have middle := (List.prefix_append _ _).trans f
  · exact ⟨u,states 0,start.trans head,allStates.trans middle,size,t.alpha⟩
  · refine ⟨_,_,(p.trans allStates).trans (List.prefix_append _ _),tail,?_,t.fold⟩
    rw [List.length_append,l _ le_rfl,children,size,muAt,foldAt]
  · intro i
    refine ⟨_,_,(p.trans (WhirGateLoop.order t.draws (Nat.zero_le i.val) i.isLt.le)).trans
      (List.prefix_append _ _),(WhirGateLoop.order t.draws i.isLt le_rfl).trans middle,?_,t.draws i⟩
    rw [List.length_append,l _ i.isLt.le,poly,size,rhoAt]
  · have e := take f
    rw [List.length_append,l _ le_rfl,children,size] at e
    rw [muAt,foldAt,e,readChildren,t.children]
  · intro i
    have e := take (WhirGateLoop.contained t.draws i middle)
    rw [List.length_append,l _ i.isLt.le,poly,size] at e
    rw [rhoAt,e,readPoly,t.cubics]


variable (base : ℕ)
theorem later (s : Setup) (k : ℕ) :
    muAt pr s base k + stride pr muTag ≤ beginAt pr s base k := by
  cases k with
  | zero => rw [muAt,beginAt,maskAt]; omega
  | succ k => exact le_rfl

theorem monotone (l j : ℕ) : StrictMono (state pr l j) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change state pr l j i < state pr l j i + polySize j i + stride pr rhoTag
  have h := stride_pos pr rhoTag
  omega

theorem first (s : Setup) (j i : ℕ) :
    beginAt pr s base j + stride pr alphaTag ≤ rhoAt pr s base j i := by
  have h := (monotone pr (beginAt pr s base j) j).monotone (Nat.zero_le i)
  exact h.trans (Nat.le_add_right _ _)

theorem earlier (s : Setup) (j i r : ℕ) (lt : i < r) :
    rhoAt pr s base j i + stride pr rhoTag ≤ rhoAt pr s base j r :=
  ((monotone pr (beginAt pr s base j) j).monotone
    (show i+1 ≤ r from lt)).trans (Nat.le_add_right _ _)

theorem last (s : Setup) (j i : ℕ) (lim : i ≤ j) :
    rhoAt pr s base j i + stride pr rhoTag ≤ muAt pr s base (j+1) :=
  ((monotone pr (beginAt pr s base j) j).monotone
    (Nat.succ_le_succ lim)).trans (Nat.le_add_right _ _)

theorem next (s : Setup) (j : ℕ) :
    beginAt pr s base j + stride pr alphaTag ≤ muAt pr s base (j+1) := by
  have h := first pr base s j 0
  have k := last pr base s j 0 (Nat.zero_le _)
  omega

theorem folds (s : Setup) : StrictMono (muAt pr s base) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := next pr base s j
  have k := later pr base s j
  have pos := stride_pos pr muTag
  omega

theorem batches (s : Setup) : StrictMono (beginAt pr s base) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := next pr base s j
  have k := later pr base s (j+1)
  have pos := stride_pos pr alphaTag
  omega

abbrev Round (s : Setup) := Σ j : Index s, Fin (j.val+1)
def address (r : Round s) := rhoAt pr s base r.1.val r.2.val

theorem separate (x y : Round s) (h : x.1 < y.1) : address pr base x < address pr base y := by
  have a := last pr base s x.1.val x.2.val (Nat.le_of_lt_succ x.2.isLt)
  have b := (folds pr base s).monotone (show x.1.val+1 ≤ y.1.val from h)
  have e := later pr base s y.1.val
  have f := first pr base s y.1.val y.2.val
  have pos := stride_pos pr rhoTag
  unfold address
  omega

theorem unique : Function.Injective (address (s := s) pr base) := by
  intro x y eq
  have h := le_antisymm (le_of_not_gt (fun lt => (separate pr base y x lt).ne eq.symm))
    (le_of_not_gt (fun lt => (separate pr base x y lt).ne eq))
  rcases x with ⟨i,l⟩
  rcases y with ⟨j,r⟩
  change i = j at h
  subst j
  have sm : StrictMono (rhoAt pr s base i.val) := by
    intro a b lt
    have first := earlier pr base s i.val a b lt
    have pos := stride_pos pr rhoTag
    omega
  have same : l = r := Fin.ext (sm.injective eq)
  rw [same]

end
end FormalProof4FHE.HasteBoots.WhirGkrSchedule
