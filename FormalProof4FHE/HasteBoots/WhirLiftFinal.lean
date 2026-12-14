module
public import FormalProof4FHE.HasteBoots.WhirFinalCube
public import FormalProof4FHE.HasteBoots.WhirInputAudit
public import FormalProof4FHE.HasteBoots.WhirCausalBack

@[expose] public section
/-! Final weight reconstruction for the main, blinded 18-variable LiftWHIR
opening. The four authenticated blocks have widths 1, 4, 4 and 3. -/
namespace FormalProof4FHE.HasteBoots.WhirLiftFinal
noncomputable section
open InputIndexedOracle (Input)
open NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State folds suffix)
open WhirFinalWeights (Saved save carry joined propagate propagate_eq)
open WhirMainInner (Batch Readers initial schedule)
open WhirMainWire (Cursor Wire shift)
open WhirStageReader (Spec Message)
open WhirMainStages (opening)
open WhirMainChecks (third batch)
open WhirMainFold (Edge)
open WhirMainSegment (program)
open WhirLiftCache (Groups)
open WhirMainColumns (combined)
open WhirVeilWire (response)
open WhirProofRounds (Opening authenticate)
open WhirMainOpenings (Final answer finish)
open WhirProofLoop (Stage Output Record challenges advance execute post)
open WhirForkExecution (Check next)
open WhirPublicRounds (Poly)
open WhirBooleanRows (table)
open WhirFinalCube (pack)
open WhirNttBlocks (read)
variable {S R : Type} {q b k d n g p r m : ℕ}

def draws (x : Record k) := List.ofFn (challenges x)

theorem draws_len (x : Record k) : (draws x).length = k := List.length_ofFn

structure Run where
  x : Record 1
  y : Record 4
  z : Record 4
  t : Record 3
  a : Saved K
  b : Saved K
  c : Saved K

def Run.alphas (s : Run) := draws s.x ++ draws s.y ++ draws s.z ++ draws s.t

theorem size (s : Run) : s.alphas.length = 12 := by
  simp only [Run.alphas,List.length_append,draws_len]

def sequential (s : Run) (v : Batch) :=
  let first := s.a.apply 17 (folds (draws s.x) (initial v).weight)
  let second := s.b.apply 13 (folds (draws s.y) first)
  let third := s.c.apply 9 (folds (draws s.z) second)
  folds (draws s.t) third

def rebuild (s : Run) (v : Batch) (cube : List K) (i : ℕ) :=
  let u := read cube i + propagate s.alphas (v.alpha 0) v.first 6 i
  let v' := u + propagate s.alphas (v.alpha 1) v.second 6 i
  let a := s.a.add (s.alphas.drop 1) i v'
  let b := s.b.add (s.alphas.drop 5) i a
  s.c.add (s.alphas.drop 9) i b

theorem deep (s : Run) (v : Batch) (i : ℕ) (hi : i < 2^6) :
    folds s.alphas (initial v).weight i =
      folds s.alphas v.weights i + propagate s.alphas (v.alpha 0) v.first 6 i +
        propagate s.alphas (v.alpha 1) v.second 6 i := by
  have eq : (initial v).weight = fun j =>
      (v.weights j + v.first * table (v.alpha 0) (6+s.alphas.length) j) +
        v.second * table (v.alpha 1) (6+s.alphas.length) j := by
    rw [size]
    funext j
    exact (add_assoc _ _ _).symm
  rw [eq,suffix _ _ _ _ _ _ hi,suffix _ _ _ _ _ _ hi,propagate_eq _ _ _ _ _ hi,
    propagate_eq _ _ _ _ _ hi]

theorem reconstructed (s : Run) (v : Batch) (cube : List K)
    (base : cube = pack 64 (folds s.alphas v.weights)) (i : ℕ) (hi : i < 2^6) :
    sequential s v i = rebuild s v cube i := by
  have get : read cube i = folds s.alphas v.weights i := by
    rw [base,WhirNttBlocks.read,List.getElem?_eq_getElem (by rw [pack,List.length_ofFn]; exact hi),Option.getD_some]
    simp only [pack,List.getElem_ofFn]
  have one : s.alphas.drop 1 = draws s.y ++ draws s.z ++ draws s.t := by
    rw [Run.alphas,List.append_assoc,List.append_assoc,List.drop_left' (draws_len _),List.append_assoc]
  have five : s.alphas.drop 5 = draws s.z ++ draws s.t := by
    rw [Run.alphas,List.append_assoc,List.drop_left' (by simp [draws_len])]
  have nine : s.alphas.drop 9 = draws s.t := by
    rw [Run.alphas,List.drop_left' (by simp [draws_len])]
  unfold sequential rebuild
  dsimp only
  rw [get,← deep s v i hi,one,five,nine,carry s.c _ _ _ _ hi (by simp [draws_len]),
    ← joined,carry s.b _ _ _ _ hi (by simp [draws_len]),
    ← joined,List.append_assoc,carry s.a _ _ _ _ hi (by simp [draws_len])]
  simp only [Run.alphas,List.append_assoc,joined]

theorem finish_congr (tr : Transcript) (proof : Final) (ctx root : Digest) (g : ℕ) (omega : K)
    (alpha : Fin 3 → K) (sigma : K) (w v : ℕ → K) (eq : ∀ i < 64, w i = v i) :
    finish tr proof ctx root g omega alpha w sigma = finish tr proof ctx root g omega alpha v sigma := by
  have dot : WhirMainOpenings.accumulate proof w 64 = WhirMainOpenings.accumulate proof v 64 := by
    rw [WhirMainOpenings.accumulated,WhirMainOpenings.accumulated]
    exact Finset.sum_congr rfl fun i hi => congrArg (WhirMainOpenings.target proof i * ·)
      (eq i (Finset.mem_range.mp hi))
  simp only [finish,dot]

theorem assoc {A B C : Type} (x : Check A) (f : A → Check B) (h : B → Check C) :
    next (next x f) h = next x (fun v => next (f v) h) := by
  induction x with
  | pure a => cases a <;> rfl
  | start input tail ih => exact congrArg (OracleProgram.Program.start input) ih
  | read input offset count tail ih =>
    exact congrArg (OracleProgram.Program.read input offset count) (funext ih)
  | hash input tail ih => exact congrArg (OracleProgram.Program.hash input) (funext ih)

theorem guarded {A B : Type} (ok : Prop) (x : Check A) (f : A → Check B) :
    next (WhirForkExecution.guard ok x) f = WhirForkExecution.guard ok (next x f) := by
  unfold WhirForkExecution.guard
  split <;> rfl

/-- One completed fold block together with the points and gamma retained
for the final update. Values used in sigma do not enter the weight table. -/
structure Block (k : ℕ) where
  recs : Record k
  saved : Saved K

def Block.apply (a : Block k) (d : ℕ) (w : ℕ → K) :=
  a.saved.apply d (folds (draws a.recs) w)

def retain (c : Edge S R q b k d n g) (s : State K) (st : Stage k)
    (out : Output k) (resp : Fin (2^b) → K) : Block k :=
  ⟨out.trace,save (WhirProofLoop.update c.w b k d n st.msg out.reply resp
    (advance k st.checks out.trace s)) out.reply.gamma⟩

theorem shift_weights (c : Edge S R q b k d n g) (s : State K) (st : Stage k)
    (out : Output k) (resp : Fin (2^b) → K) :
    (shift c s st out resp).weight = (retain c s st out resp).apply d s.weight := by
  rw [shift,WhirFinalWeights.next]
  let a := retain c s st out resp
  exact congrArg (a.saved.apply d) (WhirCausalBack.shape st.checks out.trace s 0).2.1

variable (ctx : Digest) (fuel : ℕ) (pr : Digest)
    (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r) (msg : Message spec)
    (G : Groups m r) (data : Wire G)

def firstK (c : Edge S R q 19 1 17 106 g) (f : Cursor → Block 1 → Check Unit) : Check Unit :=
  let v := opening spec msg pr
  WhirForkExecution.guard (msg.suffix = WhirVeilOffsets.suffix data.otp data.tail ∧
      msg.rhs = WhirMultiProof.extValue data.otp) <|
  next (program c 0 fuel (initial v) msg.out.second.1 data.first) fun out =>
    let xs := out.reply.queries.post.input
    let y := WhirMainWire.veil G data xs
    next (batch pr fuel G data.columns ctx data.tree xs out.reply.post v.tail y data.quot) fun a =>
      let resp := response xs (combined G data.columns xs msg.out.fold.xs) y c.w (challenges out.trace)
      f ⟨shift c (initial v) data.first out resp,a.1,data.first.msg.nextRoot⟩
        (retain c (initial v) data.first out resp)

theorem first_eq (c : Edge S R q 19 1 17 106 g) (f : Cursor → Check Unit)
    (h : Cursor → Block 1 → Check Unit)
    (same : ∀ x a, x.state.weight = a.apply 17 (initial (opening spec msg pr)).weight → f x = h x a) :
    next (WhirMainWire.first ctx fuel pr spec msg G data c) f =
      firstK ctx fuel pr spec msg G data c h := by
  unfold WhirMainWire.first firstK
  dsimp only
  rw [guarded,assoc]
  apply congrArg (WhirForkExecution.guard _)
  apply congrArg (next _)
  funext out
  rw [assoc]
  apply congrArg (next _)
  funext a
  exact same _ _ (shift_weights _ _ _ _ _)

def middleK (c : Edge S R q b k d n g) (round : ℕ) (st : Stage k) (op : Opening k) (x : Cursor)
    (f : Cursor → Block k → Check Unit) : Check Unit :=
  next (program c round fuel x.state x.input st) fun out =>
  next (authenticate ctx x.root round b out.reply.queries.unique op) fun _ =>
    let resp := answer c.w (challenges out.trace) op out.reply.queries (b := b)
    f ⟨shift c x.state st out resp,out.reply.post,st.msg.nextRoot⟩ (retain c x.state st out resp)

theorem middle_eq (c : Edge S R q b k d n g) (round : ℕ) (st : Stage k) (op : Opening k)
    (x : Cursor) (f : Cursor → Check Unit) (h : Cursor → Block k → Check Unit)
    (same : ∀ y a, y.state.weight = a.apply d x.state.weight → f y = h y a) :
    next (WhirMainWire.middle ctx fuel c round st op x) f = middleK ctx fuel c round st op x h := by
  rw [WhirMainWire.middle,middleK,assoc]
  apply congrArg (next _)
  funext out
  rw [assoc]
  apply congrArg (next _)
  funext u
  exact same _ _ (shift_weights _ _ _ _ _)

/-- Reuse the unchanged authentication and final coset checks with a
64-entry callback evaluated once, after all twelve challenges are known. -/
def deferred (eval : List K → List K) : Check Unit :=
  let sc := schedule pr grind base
  firstK ctx fuel pr spec msg G data sc.first fun x a =>
  middleK ctx fuel sc.second 1 data.second data.op1 x fun y b =>
  middleK ctx fuel (third pr grind base) 2 data.third data.op2 y fun z c =>
  next (execute pr 3 fuel 3 data.polys 0 z.input z.state.sigma) fun t =>
    let trace : Run := ⟨a.recs,b.recs,c.recs,t,a.saved,b.saved,c.saved⟩
    let e := advance 3 data.polys t z.state
    finish ⟨post 3 t z.input,pr⟩ data.proof ctx z.root g sc.last.w (challenges t)
      (rebuild trace (opening spec msg pr) (eval trace.alphas)) e.sigma

theorem program_eq (eval : List K → List K)
    (exactCube : ∀ xs, xs.length = 12 →
      eval xs = pack 64 (folds xs (opening spec msg pr).weights)) :
    WhirMainWire.verify ctx fuel pr grind base spec msg G data =
      deferred ctx fuel pr grind base spec msg G data eval := by
  unfold WhirMainWire.verify deferred
  dsimp only
  apply first_eq
  intro x a hx
  apply middle_eq
  intro y b hy
  apply middle_eq
  intro z c hz
  rw [WhirMainWire.last]
  apply congrArg (next _)
  funext t
  apply finish_congr
  intro i hi
  let trace : Run := ⟨a.recs,b.recs,c.recs,t,a.saved,b.saved,c.saved⟩
  have h := (WhirCausalBack.shape data.polys t z.state 0).2.1
  rw [hz,hy,hx] at h
  exact (congrFun h i).trans (reconstructed trace (opening spec msg pr) _
    (exactCube _ (size trace)) i hi)

theorem recorded_weights {w : InputIndexedOracle.World} {obs : List Observation}
    (draw : WhirStageAudit.Draws pr fuel spec msg w obs) :
    (opening spec msg pr).weights =
      WhirJointWeights.compress
        (WhirStageWire.assemble spec.book msg.values msg.cross msg.out.gamma.2).weights
        msg.out.beta.2 := by
  have h := (WhirStageReader.parsed spec msg (pr := pr) ⟨fuel,draw.1⟩ draw.2.1).2
  change WhirJointWeights.compress (WhirStageReader.read spec pr (WhirStageReader.pre spec msg)).pkt.weights
    (spec.base (WhirStageReader.pre spec msg)).beta = _
  rw [h,draw.2.2]

/-- A callback only needs to be exact at the length generated by the
main four-round verifier. -/
abbrev Callback (spec : Spec p r) := Digest → Message spec → List K → List K

def Exact (spec : Spec p r) (eval : Callback spec) :=
  ∀ pr msg xs, xs.length = 12 →
    eval pr msg xs = pack 64 (folds xs (opening spec msg pr).weights)

def adapt {p' : ℕ} {spec : Spec p r} (eval : Callback spec) (h : p = p') :
    Callback (WhirStageReader.resize spec h) := by
  subst p'
  exact eval

theorem adapt_exact {p' : ℕ} {spec : Spec p r} {eval : Callback spec}
    (ok : Exact spec eval) (h : p = p') :
    Exact (WhirStageReader.resize spec h) (adapt eval h) := by
  subst p'
  exact ok

section
open WhirMainStages (Machine bits)
open WhirLookupRegistration (Setup Prelude)
open WhirRootRegistration (Registry packets root)
open WhirAuxFork (Parent)
open WhirTableInput (Side groups payload)
open WhirRepresentative (step)
variable {br ks : Setup} {gl gr rl rr pl pk index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest)
    [NeZero k] (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (u : Side gl) (v : Side gr) (x y : Machine k q) (lc rc : Digest)
    (left : Callback l) (right : Callback z)

def checks (hl : 0 < gl) (hr : 0 < gr) (a : Parent) : Check Unit :=
  let pkg := packets reg a
  next (deferred lc fuel pr (bits pow18) x _ pkg.left.payload _
      (payload u rl hl a) (adapt left pkg.leftWidth pr pkg.left.payload)) fun _ =>
    deferred rc fuel pr (bits pow18) y _ pkg.right.payload _
      (payload v rr hr a) (adapt right pkg.rightWidth pr pkg.right.payload)

omit [NeZero k] in
theorem checks_eq (hl : 0 < gl) (hr : 0 < gr)
    (le : Exact l left) (re : Exact z right) :
    checks l z pow18 pr q fuel reg u v x y lc rc left right hl hr =
      WhirWireAudit.checks l z pow18 pr q fuel reg (groups u rl hl) (groups v rr hr)
        x y lc rc (payload u rl hl) (payload v rr hr) := by
  funext a
  unfold checks WhirWireAudit.checks
  dsimp only
  rw [program_eq _ _ _ _ _ _ _ _ _ _ (adapt_exact le (packets reg a).leftWidth pr _),program_eq _ _ _ _ _ _ _ _ _ _ (adapt_exact re (packets reg a).rightWidth pr _)]

def verifier : Check (WhirForkVerifier.Result k) :=
  if h : 0 < gl ∧ 0 < gr then
    let check := checks l z pow18 pr q fuel reg u v x y lc rc left right h.1 h.2
    let run := WhirWirePrelude.machine pr fuel attempts mode check l z (packets reg) pow18 q ctx
    WhirInputAudit.screen (WhirInputAudit.allow u v rl rr)
      (WhirDigestFinish.finish (step k) run q
        (WhirFinishedAudit.select l z pr reg (groups u rl h.1) (groups v rr h.2)
          lc rc (payload u rl h.1) (payload v rr h.2)))
  else .pure none

theorem verifier_eq (le : Exact l left) (re : Exact z right) :
    verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc left right =
      WhirInputAudit.verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc := by
  unfold verifier WhirInputAudit.verifier
  split
  · rename_i h
    rw [checks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le re]
    rfl
  · rfl
end


open ConcreteNTTGoldTable (newTable)

/-- Resolve the stage tag from the same table constructor as the reader. -/
def resolve : Option ℕ → WhirFinalCube.Plan
  | none => none
  | some width =>
    match newTable width.log2 with
    | .created table => some (width.log2,table)
    | _ => none

/-- Geometry checked by the virtual branch, with a successful plan lookup. -/
def Supported (laneVars logical : ℕ) : Option ℕ → Prop
  | none => True
  | some width => width = 2^width.log2 ∧ 2^laneVars ≤ width ∧
      width ≤ 2^(laneVars+logical) ∧ ∃ table, newTable width.log2 = .created table

theorem resolve_ok {laneVars logical : ℕ} {tag : Option ℕ}
    (h : Supported laneVars logical tag) :
    tag = WhirFinalCube.tag (resolve tag) ∧ WhirFinalCube.Valid laneVars logical (resolve tag) := by
  cases tag with
  | none => exact ⟨rfl,True.intro⟩
  | some width =>
    obtain ⟨eq,lo,hi,t,found⟩ := h
    have below := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_eq eq)
    have above := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (eq.symm.trans_le hi)
    simp only [resolve,found]
    exact ⟨congrArg some eq,below,above,found⟩

theorem cube_length (s : Run) :
    6+s.alphas.length = 18 ∧ (s.alphas.drop 1).length = 11 ∧
      (s.alphas.drop 5).length = 7 ∧ (s.alphas.drop 9).length = 3 := by
  simp [size]

end
end FormalProof4FHE.HasteBoots.WhirLiftFinal
