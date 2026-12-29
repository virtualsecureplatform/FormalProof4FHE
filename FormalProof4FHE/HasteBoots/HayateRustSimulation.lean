module
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
/-!
# Simulation of normal ULLBC execution

The shadow store agrees with the actual zero test only on retained
registers. A copy from a forgotten register becomes nondeterministic.
Switch defaults exclude exactly their listed cases before projection.
The proof works for any register mask and any numbering of internal nodes
satisfying the decidable test that guards only touch the right exits.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSimulation
open HayateRustMir HayateRustCalls HayateRustFlow

noncomputable section
variable {D : Type} {r t : Register} {s : Store} {mask : Nat}

def Agrees (mask : Nat) (r : Register) (s : Store) : Prop :=
  ∀ i, mask.testBit i = true → s i = (r i == 0)

theorem Agrees.set (h : Agrees mask r s) (d n : Nat) :
    Agrees mask (HayateRustMir.set r d n) (update s d (n == 0)) := by
  intro i hi
  by_cases eq : i = d
  · simp only [update,HayateRustMir.set,eq,ite_true]
  · simpa only [update,HayateRustMir.set,ite_eq_right eq] using h i hi

theorem Agrees.omit (h : Agrees mask r s) (d n : Nat) (hd : mask.testBit d = false) :
    Agrees mask (HayateRustMir.set r d n) s := by
  intro i hi
  have ne : i ≠ d := by rintro rfl; simp [hd] at hi
  simpa only [HayateRustMir.set,ite_eq_right ne] using h i hi

/-- A single retained instruction, or a stutter if the mask forgets it. -/
def Adds (s t : Store) (es : List (Event D)) : Option Output → Prop
  | none => s = t ∧ es = []
  | some op => ∀ {g : Graph} {pc dst : Nat} {us : List (Event D)},
      ⟨pc,op.act,dst⟩ ∈ g → (∀ e ∈ repeatAt pc op.worker, e ∈ g) →
      Path g dst t us → Path g pc s (es ++ us)

theorem Adds.one {op : Action} (b : Bool) (x : D) (ok : enabled op s) :
    Adds s (effect s b op) (emit b x op) (some (single op)) := by
  intro g pc dst us here _ path
  exact .step b x here ok path

theorem callbacks_path {o : Option SiteRef} {ts : List (Tick D)}
    (workers : Workers o ts) {g : Graph} {pc : Nat} {us : List (Event D)}
    (loops : ∀ e ∈ repeatAt pc (o.map SiteRef.letter), e ∈ g)
    (path : Path g pc s us) :
    Path g pc s (events ts ++ us) := by
  cases workers with
  | none => exact path
  | callbacks ref xs =>
    induction xs with
    | nil => exact path
    | cons x _ ih =>
      have here : ⟨pc,.visit ref.letter,pc⟩ ∈ g := loops _ List.mem_cons_self
      exact .step true x here trivial ih

theorem assigned (x : D) (h : Agrees mask r s) {v : Rhs} {n : Nat}
    (valid : v.allows r n) (d : Nat) :
    Adds s (update s d (n == 0)) ([] : List (Event D)) (some (single (v.action mask d))) := by
  cases v with
  | any => exact Adds.one (op := .unknown d) (n == 0) x trivial
  | tag k =>
    change n = k at valid
    subst n
    exact Adds.one (op := .set d (k == 0)) true x trivial
  | read j =>
    change n = r j at valid
    subst n
    cases hj : mask.testBit j
    · simp only [Rhs.action,hj,Bool.false_eq_true,ite_false]
      exact Adds.one (op := .unknown d) (r j == 0) x trivial
    · simp only [Rhs.action,hj,ite_true,← h j hj]
      exact Adds.one (op := .copy d j) true x trivial

theorem simulated (x₀ : D) (h : Agrees mask r s) {op : Instruction} {ts : List (Tick D)}
    (run : Step op r ts t) :
    ∃ u, Agrees mask t u ∧ Adds s u (events ts) (op.project mask) := by
  cases run with
  | put r d n v valid =>
    cases hd : mask.testBit d
    · exact ⟨s,h.omit d n hd,by simp [Instruction.project,hd,Adds,events]⟩
    · exact ⟨_,h.set d n,by rw [Instruction.project,ite_eq_left hd]; exact assigned x₀ h valid d⟩
  | unwrap r i ok =>
    refine ⟨s,h,?_⟩
    cases hi : mask.testBit i
    · simp [Instruction.project,hi,Adds,events]
    · rw [Instruction.project,ite_eq_left hi]
      have enabledAt : s i = true := by rw [h i hi,ok]; rfl
      intro _ _ _ _ here _ path
      exact .step true x₀ here enabledAt path
  | visit r ref x =>
    exact ⟨s,h,Adds.one (op := .visit ref.letter) true x trivial⟩
  | @invoke w ts r ref d n how x workers =>
    refine ⟨_,h.set d n,?_⟩
    intro g pc dst us here loops path
    have en : enabled (how.action ref.letter d) s := by cases how <;> trivial
    have store : effect s (how.accept n) (how.action ref.letter d) = update s d (n == 0) := by
      cases how <;> simp [effect,Poll.action,Poll.accept]
    have emitted : emit (how.accept n) x (how.action ref.letter d) =
        [⟨ref.letter,how.accept n,x⟩] := by cases how <;> rfl
    change ⟨pc,how.action ref.letter d,dst⟩ ∈ g at here
    rw [show events (ts ++ [.call ref (how.accept n) x]) =
      events ts ++ [⟨ref.letter,how.accept n,x⟩] from List.flatMap_append,List.append_assoc]
    apply callbacks_path workers loops
    rw [← emitted]
    exact .step (how.accept n) x here en (by rw [store]; exact path)

theorem events_append (xs ys : List (Tick D)) :
    events (xs ++ ys) = events xs ++ events ys := List.flatMap_append

def Chain (s t : Store) (es : List (Event D)) (ops : List Output) :=
  ∀ {g : Graph} {pc serial dst : Nat} {us : List (Event D)},
    (∀ e ∈ main pc serial dst ops, e ∈ g) →
    (∀ e ∈ callbacks pc serial ops, e ∈ g) →
    Path g dst t us → Path g (head pc dst ops) s (es ++ us)

theorem chained (x₀ : D) (h : Agrees mask r s) {ops : List Instruction}
    {ts : List (Tick D)} (run : Steps ops r ts t) :
    ∃ u, Agrees mask t u ∧ Chain s u (events ts) (ops.filterMap (Instruction.project mask)) := by
  induction run generalizing s with
  | nil =>
    refine ⟨s,h,?_⟩
    intro _ _ _ _ _ _ _ path
    exact path
  | @cons op ops r mid last xs ys first tail ih =>
    obtain ⟨u,hu,now⟩ := simulated x₀ h first
    obtain ⟨v,hv,later⟩ := ih hu
    refine ⟨v,hv,?_⟩
    rw [events_append,List.filterMap_cons]
    cases ho : op.project mask with
    | none =>
      rw [ho] at now
      obtain ⟨eq,empty⟩ := now
      rw [eq,empty,List.nil_append]
      exact later
    | some out =>
      rw [ho] at now
      intro g pc serial dst us seq rep path
      change ∀ e ∈ (⟨pc,out.act,head serial dst _⟩ : Edge) :: main serial (serial+1) dst _, e ∈ g at seq
      change ∀ e ∈ repeatAt pc out.worker ++ callbacks serial (serial+1) _, e ∈ g at rep
      rw [List.append_assoc]
      exact now (seq _ List.mem_cons_self) (fun e he => rep e (List.mem_append.mpr (.inl he)))
        (later (fun e he => seq e (List.mem_cons_of_mem _ he))
          (fun e he => rep e (List.mem_append.mpr (.inr he))) path)

theorem events_test (gs : List Guard) :
    events (gs.map (Tick.test (D := D))) = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

theorem arm_unmarked {a : Arm} (h : Agrees mask r s) (test : a.allows r)
    (no : a.marker = none) :
    a.project mask = .skip ∨ ∃ b, a.project mask = .guard a.slot b ∧ s a.slot = b := by
  unfold Arm.allows at test
  rw [Arm.project,no]
  by_cases tracked : mask.testBit a.slot = true
  · rw [h _ tracked]
    by_cases zero : r a.slot = 0
    · rw [zero] at test
      simp only [tracked,Bool.not_true,Bool.false_eq_true,ite_false,zero,beq_self_eq_true]
      cases pos : a.positive
      · rw [pos] at test
        simp only [test,Bool.false_eq_true,ite_false]
        exact .inl trivial
      · rw [pos] at test
        simp only [test,ite_true]
        split <;> simp
    · have different : a.positive = true → (a.tags == [0]) = false := by
        intro ha
        rw [ha] at test
        by_cases eq : a.tags = [0]
        · simp [eq,zero] at test
        · exact beq_eq_false_iff_ne.mpr eq
      simp only [tracked,Bool.not_true,Bool.false_eq_true,ite_false,beq_eq_false_iff_ne.mpr zero]
      cases pos : a.positive
      · simp only [Bool.false_eq_true,ite_false]
        split <;> simp
      · simp only [ite_true,different pos,Bool.false_eq_true,ite_false]
        split <;> simp
  · simp [tracked]

theorem branch_step {a : Arm} (x : D) (h : Agrees mask r s) (test : a.allows r)
    {g : Graph} {pc : Nat} {us : List (Event D)}
    (edge : ⟨pc,a.project mask,a.dst⟩ ∈ g) (path : Path g a.dst s us) :
    Path g pc s (events (markers x a.marker) ++ us) := by
  cases no : a.marker with
  | none =>
    rcases arm_unmarked h test no with eq|⟨v,eq,hv⟩
    · rw [eq] at edge
      exact .step true x edge trivial path
    · rw [eq] at edge
      exact .step true x edge hv path
  | some ref =>
    rw [Arm.project,no] at edge
    exact .step true x edge trivial path

variable {m : Method} {b : Block} {onGuard : Guard → Bool}

def Permitted (onGuard : Guard → Bool) (ts : List (Tick D)) :=
  ∀ g, Tick.test g ∈ ts → onGuard g = true

def active (m : Method) (onGuard : Guard → Bool) :=
  narrow m.graph m.tests onGuard

theorem clean_prefix (member : b ∈ m.blocks) (safe : m.clean = true)
    {e : Edge} (use : e ∈ b.spine m ++ b.repeats m) : e ∈ active m onGuard := by
  have localCheck : b.clean m = true := List.all_eq_true.mp safe b member
  refine List.mem_filter.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · rcases List.mem_append.mp use with use | use
    · exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨b,member,List.mem_append.mpr (.inl use)⟩))
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b,member,use⟩))
  · intro g hg
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp localCheck g hg)).1
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp ok e use))

theorem clean_branch (member : b ∈ m.blocks) (safe : m.clean = true)
    {e : Edge} (use : e ∈ b.fan m)
    (permitted : ∀ g ∈ checks m b e.dst, onGuard g = true) :
    e ∈ active m onGuard := by
  have localCheck : b.clean m = true := List.all_eq_true.mp safe b member
  refine List.mem_filter.mpr ⟨List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨b,member,List.mem_append.mpr (.inr use)⟩)),List.all_eq_true.mpr ?_⟩
  intro g hg
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp localCheck g hg)).2
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp ok with atProbe | clear
  · cases test : g.applies e
    · exact .inl rfl
    · exact .inr (permitted g (List.mem_filter.mpr
        ⟨hg,Bool.and_eq_true_iff.mpr ⟨atProbe,(Bool.and_eq_true_iff.mp test).2⟩⟩))
  · exact .inl (List.all_eq_true.mp clear e use)

theorem finish_block (x₀ : D) (member : b ∈ m.blocks) (safe : m.clean = true)
    {u : Store} (agree : Agrees m.mask t u)
    {before : List (Event D)} (body : Chain s u before (b.outputs m))
    {ts : List (Tick D)} {dst : Nat} (term : Exit m b t (b.endOp.exits m.checked) ts dst)
    (allowed : Permitted onGuard ts) {rest : List (Event D)}
    (tail : Path (active m onGuard) dst u rest) :
    Path (active m onGuard) (b.number+1) s (before ++ (events ts ++ rest)) := by
  have seq : ∀ e ∈ b.spine m, e ∈ active m onGuard :=
    fun e he => clean_prefix member safe (List.mem_append.mpr (.inl he))
  have rep : ∀ e ∈ b.repeats m, e ∈ active m onGuard :=
    fun e he => clean_prefix member safe (List.mem_append.mpr (.inr he))
  generalize shape : b.endOp.exits m.checked = ends at term
  cases term with
  | goto pc =>
    rw [Block.spine,shape] at seq
    dsimp only at seq
    cases empty : (b.outputs m).isEmpty
    · rw [ite_eq_right (by simp [empty])] at seq
      have p := body seq rep tail
      rw [head,empty] at p
      exact p
    · rw [ite_eq_left empty] at seq
      have start : Path (active m onGuard) (b.number+1) u rest :=
        .step true x₀ (seq _ List.mem_cons_self) trivial tail
      have eq : b.outputs m = [] := List.isEmpty_iff.mp empty
      rw [eq] at body
      exact body (pc := b.number+1) (serial := b.serial)
        (by simp [main]) (by simp [callbacks]) start
  | @branch arms a x taken test =>
    rw [Block.spine,shape] at seq
    dsimp only at seq
    have edge : ⟨b.sink m,a.project m.mask,a.dst⟩ ∈ active m onGuard := by
      apply clean_branch member safe
      · rw [Block.fan,shape]
        exact List.mem_map.mpr ⟨a,taken,rfl⟩
      · intro g hg
        exact allowed g (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,hg,rfl⟩)))
    have p := body seq rep (branch_step x agree test edge tail)
    have entry : head (b.number+1) (b.sink m) (b.outputs m) = b.number+1 := by
      simp only [head,Block.sink]
      cases b.outputs m <;> rfl
    rw [entry] at p
    rw [events_append,events_test,List.nil_append]
    exact p

theorem walk (x₀ : D) (safe : m.clean = true)
    {ts : List (Tick D)} {pc : Nat} (run : Walk m pc r ts)
    (allowed : Permitted onGuard ts) (agree : Agrees m.mask r s) :
    Path (active m onGuard) pc s (events ts) := by
  induction run generalizing s with
  | done => exact .halt s
  | @enter b r t dst xs ys zs member body term next ih =>
    obtain ⟨u,hu,p⟩ := chained x₀ agree body
    have ok : Permitted onGuard ys :=
      fun g hg => allowed g (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hg))))
    have rest := ih (fun g hg => allowed g (List.mem_append.mpr (.inr hg))) hu
    rw [events_append,events_append,List.append_assoc]
    exact finish_block x₀ member safe hu p term ok rest

theorem accepting (x₀ : D) (safe : m.clean = true)
    {ts : List (Tick D)} (run : Walk m 1 r ts) (allowed : Permitted onGuard ts) :
    Accepts (active m onGuard) (events ts) :=
  ⟨fun i => r i == 0,walk x₀ safe run allowed fun _ _ => rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustSimulation
