module
public import FormalProof4FHE.HasteBoots.WhirForkExecution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProofProgram
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Check Passed next split returned checked)
open WhirMultiProof (Entry Group group node parents run check hashLeaves Verified)
open WhirSharedMachine (history exposed)
open WhirMerkleCache (cache)
noncomputable section

variable {S R A P : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (w : World)

def hash (x : Input) : Check Digest := .hash x fun d => .pure (some d)

theorem recorded {x : Input} {d : Digest}
    (ok : Passed w (history step q start w).2 (hash x) d) :
    cache step start q w x = some d := by
  rw [WhirMerkleCache.cache_eq]
  have eq : block w x 0 64 = d := Option.some.inj ok.1
  refine ⟨List.any_eq_true.mpr ?_,eq⟩
  refine ⟨.hash x (List.ofFn (block w x 0 64)),ok.2.subset ?_,by simp [exposed]⟩
  exact List.mem_singleton_self _

def leaves (encode : ℕ → P → Input) (opened : ℕ → P) : List ℕ → Check (List Digest)
  | [] => .pure (some [])
  | i::is => next (hash (encode i (opened i))) fun d =>
      next (leaves encode opened is) fun ds => .pure (some (d::ds))

theorem leaves_ok (encode : ℕ → P → Input) (opened : ℕ → P) {js : List ℕ} {ds : List Digest}
    (ok : Passed w (history step q start w).2 (leaves encode opened js) ds) :
    hashLeaves encode opened (cache step start q w) js = some ds := by
  induction js generalizing ds with
  | nil =>
    rw [leaves] at ok
    rw [← returned ok,hashLeaves]
  | cons i js ih =>
    rw [leaves] at ok
    obtain ⟨d,hd,tail⟩ := split ok
    obtain ⟨ts,ht,h⟩ := split tail
    rw [← returned h,hashLeaves,recorded step start q w hd,ih ht]
    rfl

def level (l : ℕ) : List Group → Check (List Entry)
  | [] => .pure (some [])
  | (i,p)::gs => next (hash (node l i p)) fun d =>
      next (level l gs) fun xs => .pure (some ((i,d)::xs))

theorem level_ok {l : ℕ} {gs : List Group} {xs : List Entry}
    (ok : Passed w (history step q start w).2 (level l gs) xs) :
    parents (cache step start q w) l gs = some xs := by
  induction gs generalizing xs with
  | nil =>
    rw [level] at ok
    rw [← returned ok,parents]
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    rw [level] at ok
    obtain ⟨d,hd,tail⟩ := split ok
    obtain ⟨ts,ht,h⟩ := split tail
    rw [← returned h,parents,recorded step start q w hd,ih ht]
    rfl

def ensure (p : Prop) [Decidable p] (k : Check A) : Check A :=
  if p then k else .pure none

theorem ensured {p : Prop} [Decidable p] {k : Check A} {v : A} {log : List Observation}
    (ok : Passed w log (ensure p k) v) : p ∧ Passed w log k v := by
  unfold ensure at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · have bad : (none : Option A) = some v := ok.1
    contradiction

theorem rejected {log : List Observation} {v : A} (ok : Passed w log (.pure none) v) : False :=
  by
    have bad : (none : Option A) = some v := ok.1
    contradiction

def tree (root : Digest) : ℕ → ℕ → List Entry → List Digest → Check Unit
  | 0, _, xs, aux => ensure (aux = [] ∧ xs = [(0,root)]) (.pure (some ()))
  | h+1, l, xs, aux =>
    match group xs aux with
    | none => .pure none
    | some (gs,rest) => next (level (l+1) gs) fun ys => tree root h (l+1) ys rest

theorem tree_ok {root : Digest} {depth l : ℕ} {xs : List Entry} {aux : List Digest}
    (ok : Passed w (history step q start w).2 (tree root depth l xs aux) ()) :
    run (cache step start q w) root depth l xs aux = true := by
  induction depth generalizing l xs aux with
  | zero =>
    rw [tree] at ok
    exact decide_eq_true (ensured w ok).1
  | succ depth ih =>
    rw [tree] at ok
    rw [run]
    cases hg : group xs aux with
    | none =>
      rw [hg] at ok
      exact (rejected w ok).elim
    | some pair =>
      obtain ⟨gs,rest⟩ := pair
      rw [hg] at ok
      obtain ⟨ys,hl,hr⟩ := split ok
      simp only [level_ok step start q w hl]
      exact ih hr

def verify (encode : ℕ → P → Input) (opened : ℕ → P) (root : Digest) (depth : ℕ)
    (js : List ℕ) (aux : List Digest) : Check Unit :=
  next (leaves encode opened js) fun ds =>
    ensure (depth ≤ 32 ∧ js ≠ [] ∧ js.length = ds.length ∧
      js.Pairwise (· < ·) ∧ ∀ i ∈ js, i < 2^depth)
      (tree root depth 0 (js.zip ds) aux)

theorem verified {encode : ℕ → P → Input} {opened : ℕ → P} {root : Digest} {depth : ℕ}
    {js : List ℕ} {aux : List Digest}
    (ok : Passed w (history step q start w).2 (verify encode opened root depth js aux) ()) :
    Verified encode opened (cache step start q w) root depth js aux := by
  obtain ⟨ds,hl,rest⟩ := split ok
  obtain ⟨shape,h⟩ := ensured w rest
  exact ⟨ds,leaves_ok step start q w encode opened hl,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true shape,tree_ok step start q w h⟩⟩


open WhirGroupSlots (Info Table Row Blocks Matches Accepted empty fill Full root grouped)
open WhirMultiProof (bound plain ext Quartic)
open WhirCacheAgreement (Commitments)
open WhirOpeningRows (Flat lanes)

def each (f : A → Check Unit) : List A → Check Unit
  | [] => .pure (some ())
  | x::xs => next (f x) fun _ => each f xs

theorem each_ok {log : List Observation} {f : A → Check Unit} {xs : List A}
    (ok : Passed w log (each f xs) ()) : ∀ x ∈ xs, Passed w log (f x) () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [each] at ok
    obtain ⟨_,now,rest⟩ := split ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact now
    · exact ih rest _ h

def binding (d : Info) (c : Commitments) (i : Row) : Check Unit :=
  let expected := c.roots i
  if (d i).count.val = 1 ∧ (d i).slot.val = 0 then
    ensure ((d i).tree = expected) (.pure (some ()))
  else next (hash (bound c.ctx (d i))) fun got =>
    ensure (got = expected) (.pure (some ()))

theorem binding_ok {d : Info} {c : Commitments} {i : Row}
    (ok : Passed w (history step q start w).2 (binding d c i) ()) :
    Matches d c (cache step start q w) i := by
  unfold Matches
  simp only [binding] at ok
  split
  next h =>
    rw [ite_eq_left h] at ok
    exact (ensured w ok).1
  next h =>
    rw [ite_eq_right h] at ok
    obtain ⟨d,hd,he⟩ := split ok
    rw [← (ensured w he).1]
    exact recorded step start q w hd

def filled (t : Table) :=
  ∀ a ∈ t.keys, ∀ j ∈ List.range (t.width a), (t.owner a j).isSome = true

instance (t : Table) : Decidable (filled t) := by unfold filled; infer_instance

def prepare (d : Info) (c : Commitments) (count : ℕ) : Check Table :=
  match fill d empty (List.ofFn id) with
  | none => .pure none
  | some t => ensure (filled t ∧ count = t.keys.length)
      (next (each (binding d c) (List.finRange 4)) fun _ => .pure (some t))

theorem prepare_ok {d : Info} {c : Commitments} {count : ℕ} {t : Table}
    (ok : Passed w (history step q start w).2 (prepare d c count) t) :
    Accepted d t ∧ count = t.keys.length ∧ ∀ i, Matches d c (cache step start q w) i := by
  unfold prepare at ok
  cases h : fill d empty (List.ofFn id) with
  | none =>
    rw [h] at ok
    exact (rejected w ok).elim
  | some table =>
    rw [h] at ok
    obtain ⟨⟨full,size⟩,rest⟩ := ensured w ok
    obtain ⟨_,checkedRoots,ret⟩ := split rest
    have eq := returned ret
    subst t
    refine ⟨⟨h,?_⟩,size,fun i => binding_ok step start q w
      (each_ok w checkedRoots i (List.mem_finRange _))⟩
    intro a ha j hj
    exact Option.isSome_iff_exists.mp (full a ha j (List.mem_range.mpr hj))

structure Base where
  rows : Row → List (Fin 4 → WhirMultiProof.Raw)
  masks : List (Fin 16 → WhirMultiProof.Raw)
  paths : List (List Digest)
  maskPath : List Digest

def Base.blocks (b : Base) (js : List ℕ) : Blocks :=
  fun r i => (b.rows r)[js.idxOf i]?.getD 0

def Base.mask (b : Base) (js : List ℕ) : Flat :=
  fun i => b.masks[js.idxOf i]?.getD 0

def base (d : Info) (c : Commitments) (maskRoot : Digest) (t : Table)
    (js : List ℕ) (b : Base) : Check Unit :=
  ensure (∀ r, (b.rows r).length = js.length) <|
  next (each (fun j : Fin t.keys.length =>
      verify (fun i => plain c.ctx i) (grouped t (b.blocks js) (t.keys.get j))
        (root d (t.keys.get j)) 15 js (b.paths[j.val]?.getD [])) (List.finRange t.keys.length))
    fun _ => ensure (b.masks.length = js.length) <|
      verify (fun i => plain c.ctx i) (lanes (b.mask js)) maskRoot 15 js b.maskPath

/-- The positional decoder uses an actual entry at every requested position. -/
theorem positions {log : List Observation} {d : Info} {c : Commitments} {maskRoot : Digest} {t : Table}
    {js : List ℕ} {b : Base}
    (ok : Passed w log (base d c maskRoot t js b) ()) (j : Fin js.length) :
    (∀ r, (b.rows r)[j.val]? = some (b.blocks js r js[j.val])) ∧
      b.masks[j.val]? = some (b.mask js js[j.val]) := by
  obtain ⟨rows,rest⟩ := ensured w ok
  obtain ⟨_,_,mask⟩ := split rest
  have size := (ensured w mask).1
  obtain ⟨_,_,check⟩ := split (ensured w mask).2
  have distinct : js.Nodup := (ensured w check).1.2.2.2.1.imp (fun h => Nat.ne_of_lt h)
  constructor
  · intro r
    have lt : j.val < (b.rows r).length := by rw [rows]; exact j.isLt
    simp [Base.blocks,distinct.idxOf_getElem j, List.getElem?_eq_getElem lt]
  · have lt : j.val < b.masks.length := by rw [size]; exact j.isLt
    simp [Base.mask,distinct.idxOf_getElem j, List.getElem?_eq_getElem lt]

theorem base_ok {d : Info} {c : Commitments} {maskRoot : Digest} {t : Table}
    {js : List ℕ} {b : Base}
    (setup : Passed w (history step q start w).2 (prepare d c b.paths.length) t)
    (ok : Passed w (history step q start w).2 (base d c maskRoot t js b) ()) :
    WhirOpeningRows.Accepted (b.blocks js) (b.mask js) d t c (cache step start q w) maskRoot js := by
  obtain ⟨valid,_,roots⟩ := prepare_ok step start q w setup
  obtain ⟨_,groupedOk,rest⟩ := split (ensured w ok).2
  have mask := (ensured w rest).2
  refine ⟨⟨valid,roots,?_⟩,b.maskPath,verified step start q w mask⟩
  exact ⟨fun j => b.paths[j.val]?.getD [],fun j => verified step start q w
    (each_ok w groupedOk j (List.mem_finRange _))⟩

end
end FormalProof4FHE.HasteBoots.WhirProofProgram
