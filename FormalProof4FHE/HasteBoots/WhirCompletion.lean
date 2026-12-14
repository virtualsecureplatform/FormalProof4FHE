module
public import FormalProof4FHE.HasteBoots.WhirCosetEvaluation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCompletion
open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine ObservationReplay
open WhirJointQueries (Seed Nonce queryInput powInput coord)
open scoped Classical
noncomputable section

/-- Complete only inputs outside both streams of every possible trial. -/
def eligible (t : ℕ) (x : Input) := x.length ≠ 51 ∧ ∀ s n, x ≠ queryInput s n t

def keyOf : Observation → Option Input
  | .start _ => none
  | .output x _ l | .hash x l => if 0 < l.length then some x else none

def keys (l : List Observation) := l.filterMap keyOf

theorem mem_keys (l : List Observation) (x : Input) :
    x ∈ keys l ↔ l.any (exposed x) = true := by
  simp only [keys,List.mem_filterMap,List.any_eq_true]
  apply exists_congr
  intro o
  cases o <;> simp [keyOf,exposed,and_comm]

variable {S A : Type} (step : S → Command S A) (s : S)


def reveal (u : World) (x : Input) := Observation.output x 0 (bytes u x 0 32)

def extra (t : ℕ) (u : World) (l : List Observation) :=
  ((keys l).filter (fun x => decide (eligible t x))).map (reveal u)

def full (q t : ℕ) (u : World) :=
  let h := history step q s u
  (h.1,extra t u h.2 ++ h.2)

/-- The finite auxiliary log grows to cover every coordinate outside the
trial domains. It is separate from the receipt search over touched inputs. -/
def index := (Countable.exists_injective_nat Input).choose
def inputs := Function.invFun index

theorem at_index (x : Input) : inputs (index x) = x :=
  Function.leftInverse_invFun (Countable.exists_injective_nat Input).choose_spec x

def poolKeys (m : ℕ) :=
  ((List.range m).map inputs).filter (fun x => decide (∀ t, eligible t x))

def pool (m : ℕ) (u : World) :=
  (poolKeys m).map fun x => Observation.output x 0 (bytes u x 0 m)

def ticket (q t m : ℕ) (u : World) :=
  let h := full step s q t u
  (h.1,pool m u ++ .start [] :: h.2)

def strip (l : List Observation) :=
  (l.dropWhile (fun o => match o with | .output .. => true | _ => false)).tail

theorem strip_pool (m : ℕ) (u : World) (l : List Observation) :
    strip (pool m u ++ .start [] :: l) = l := by
  unfold pool
  generalize poolKeys m = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def past (q t m : ℕ) (u : World) : Execution ((S ⊕ A) × List Observation) :=
  WriterT.mk (ticket step s q t m u,((history step q s u).2.map view ++
    extra t u (history step q s u).2) ++ pool m u)

theorem truthful_view (q : ℕ) (u : World) :
    Agrees u ((history step q s u).2.map view) := by
  have h := (OracleProgram.run_replay (take (compile step) q (s,[]))).truthful u
  rw [simulation] at h
  exact h

theorem history_eq (q : ℕ) (u v : World)
    (h : Agrees v ((history step q s u).2.map view)) :
    history step q s v = history step q s u := by
  have r := (OracleProgram.run_replay (take (compile step) q (s,[]))).replay u v
  rw [simulation,simulation] at r
  simpa only [unpack] using congrArg original (r h)


theorem replay (q t m : ℕ) : Replayable (past step s q t m) := by
  constructor
  · intro u
    refine (agrees_append _ _ _).mpr ⟨(agrees_append _ _ _).mpr ⟨truthful_view step s q u,?_⟩,?_⟩
    all_goals
      intro o ho
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho
      simp [Matches,reveal,bytes]
    rfl
  · intro u v h
    simp only [past,ticket,full,WriterT.run_mk,agrees_append] at *
    rw [history_eq step s q u v h.1.1]
    have eq : extra t v (history step q s u).2 = extra t u (history step q s u).2 := by
      apply List.map_congr_left
      intro x hx
      have e := h.1.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
      simp only [reveal,Matches,bytes,List.length_ofFn,List.ofFn_inj] at e
      change block v x 0 32 = block u x 0 32 at e
      simp only [reveal,bytes,e]
    have pe : pool m v = pool m u := by
      apply List.map_congr_left
      intro x hx
      have e := h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
      change bytes v x 0 (bytes u x 0 m).length = bytes u x 0 m at e
      rw [show (bytes u x 0 m).length = m from List.length_ofFn] at e
      rw [e]
    rw [eq,pe]

theorem free (m : ℕ) {l : List Observation} {t : ℕ} {a : Seed} {n : Nonce} (u : World)
    (h : ∀ j, WhirSharedShake.shift (coord (powInput a n) (queryInput a n t) t j) ∉
      footprint (l.map view)) :
    ∀ j, WhirSharedShake.shift (coord (powInput a n) (queryInput a n t) t j) ∉
      footprint ((l.map view ++ extra t u l) ++ pool m u) := by
  intro j hj
  obtain ⟨o,ho,mem⟩ := Finset.mem_biUnion.mp hj
  have outside (x ys : Input) (hx : eligible t x)
      (hit : WhirSharedShake.shift (coord (powInput a n) (queryInput a n t) t j) ∈
        coordinates (.output x 0 ys)) : False := by
    obtain ⟨len,dis⟩ := hx
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hit
    cases j <;> simp only [WhirSharedShake.shift,coord] at e <;> split_ifs at e <;>
      simp only [Sum.inl.injEq,Prod.mk.injEq] at e
    · exact len (e.1 ▸ by assumption)
    · exact dis a n e.1
    · exact dis a n e.1
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with prior|added
  · rcases List.mem_append.mp prior with old|new
    · exact h j (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr old,mem⟩)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp new
    exact outside x _ (of_decide_eq_true (List.mem_filter.mp hx).2) mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp added
  have hx' : ∀ t, eligible t x := of_decide_eq_true (List.mem_filter.mp hx).2
  exact outside x _ (hx' t) mem

end
end FormalProof4FHE.HasteBoots.WhirCompletion
