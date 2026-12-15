module
public import FormalProof4FHE.HasteBoots.WhirJointWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageRows
open WhirGoldFour (K)
open WhirPulled (Lane lift clear Source)
open WhirLiftSource (Rep original Pairs entry)
open WhirJointSource (Placement Values up)
open WhirJointWeights (Forms lane compress actual batch)
open WhirJointBatch (main Measured)
open WhirOtp (Memory Terms eval block joined pad)
open WhirStageWeights (packed packed_eval)
open WhirAuxLinear (combine combine_sub)
open WhirBooleanRows (dot)
open WhirLiftPhysical (collision)
open WhirJointList (Agrees Bundle Word)
open WhirLiftBatch (Row)
open Finset
open scoped Classical
noncomputable section

variable {p r h t n m : ℕ}

structure Query (p : ℕ) where
  xs : Pairs p
  fit : 2^xs.length * (4+p) ≤ 2^18

/-- Each entry refers to one physical row in a flattened table. -/
structure Record (p : ℕ) where
  off : ℕ
  row : ℕ
  masked : Lane p → NativeFields.Goldilocks

def Record.address (v : Record p) (k : Lane p) := v.off + v.row * (4+p) + k.val

def Record.read (v : Record p) (mem : Memory) (k : Lane p) :=
  lift (v.masked k - mem (v.address k))

def Record.ofRows {u : ℕ} (x : WhirLiftSource.Rows p u) (j : Fin u) : Record p :=
  ⟨x.off,j.val,x.masked j⟩

theorem read_entry {u : ℕ} (x : WhirLiftSource.Rows p u) (j : Fin u)
    (mem : Memory) (k : Lane p) :
    (Record.ofRows x j).read mem k = lift (clear (entry x j) mem k) := rfl

/-- Entries are ordered by query, then by output lane. -/
structure Stage (p r h : ℕ) where
  count : ℕ
  width : count * (4+p) = h+1
  query : Fin count → Query p
  rows : Fin r → Option (Fin count → Record p)

variable (s : Stage p r h)
def index : Fin s.count × Lane p ≃ Fin (h+1) :=
  finProdFinEquiv.trans (finCongr s.width)

theorem exponent (i : Fin s.count) (k : Lane p) :
    (index s (i,k)).val = i.val * (4+p) + k.val := by
  simp [index,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

def forms : Forms h := fun e =>
  let loc := (index s).symm e
  let q := s.query loc.1
  lane q.xs q.fit loc.2

def sent (mem : Memory) (i : Fin r) (e : Fin (h+1)) : K :=
  let loc := (index s).symm e
  match s.rows i with
  | none => 0
  | some v => (v loc.1).read mem loc.2

structure Claim where
  masked : K
  terms : Terms

def Claim.read (v : Claim) (mem : Memory) := v.masked - eval mem v.terms

def queried (v : Fin s.count → Record p) (gamma : K) : Claim where
  masked := combine (fun e : Fin (h+1) =>
    lift ((v ((index s).symm e).1).masked ((index s).symm e).2)) gamma
  terms := joined fun e : Fin (h+1) =>
    [((v ((index s).symm e).1).address ((index s).symm e).2,gamma^e.val)]

theorem queried_eq (mem : Memory) (i : Fin r) (v : Fin s.count → Record p)
    (hit : s.rows i = some v) (gamma : K) :
    (queried s v gamma).read mem = combine (sent s mem i) gamma := by
  simp only [Claim.read,queried,WhirOtp.eval_joined,combine,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [sent,hit,Record.read,map_sub,mul_sub,eval,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Algebra.smul_def,lift,mul_comm]

def cross (masked : K) (off : ℕ) : Claim := ⟨masked,block off⟩

theorem cross_eq (mem : Memory) (masked : K) (off : ℕ) :
    (cross masked off).read mem = masked - pad mem off := by
  rw [Claim.read,cross,WhirOtp.eval_block]

def aggregate (claims : Fin (t+1) → Claim) (beta : K) : Claim :=
  ⟨combine (fun j => (claims j).masked) beta,packed (fun j => (claims j).terms) beta⟩

theorem aggregate_eq (mem : Memory) (claims : Fin (t+1) → Claim) (beta : K) :
    (aggregate claims beta).read mem = combine (fun j => (claims j).read mem) beta := by
  simp only [aggregate,Claim.read,packed_eval,combine,mul_sub,sum_sub_distrib]

structure Packet (r t : ℕ) where
  weights : Forms t
  claims : Fin r → Fin (t+1) → Claim

def Packet.read (x : Packet r t) (mem : Memory) (i : Fin r) (j : Fin (t+1)) :=
  (x.claims i j).read mem

def Installed (x : Packet r t) (gamma : K) (j : Fin (t+1)) :=
  x.weights j = compress (forms s) gamma ∧
  ∀ i v, s.rows i = some v → x.claims i j = queried s v gamma

variable {setup : WhirLookupRegistration.Setup} {l : ℕ}
    {c : WhirGkrLayout.Chain setup n l} {data : WhirGkrTerminal.Data setup}
    {z : WhirLiftSource.Lift c data}

def Registered (st : Stage data.shape.extra r h) (pos : Placement c data z r 18) :=
  ∀ i : Rep data, ∃ e : Fin st.count,
    (st.query e).xs = ((original c data).toList.take z.depth) ∧
    ∀ j : Fin (z.count i), ∃ v, st.rows (pos.row i j) = some v ∧
      v e = Record.ofRows (z.rows i) j

theorem one {b f d j : ℕ} (code : WhirJointList.Domain b f (2^d+j)) {ys : Word r b f} {vals : Values r} {tails : Bundle r}
    (deg : ∀ i, (tails i).natDegree < j ∨ tails i = 0)
    (agree : Agrees code ys (up vals) tails)
    (mem : Memory) (gamma : K) (i : Fin r)
    (clean : ¬ collision (batch code ys (forms s) (sent s mem)) gamma)
    (equal : dot d (up vals i) (compress (forms s) gamma) = combine (sent s mem i) gamma) :
    actual d (forms s) (up vals i) = sent s mem i := by
  obtain ⟨a,recover⟩ := WhirJointList.recovered code ys (up vals) tails deg agree
  have eq : actual d (forms s) (WhirJointList.decoded d (WhirJointList.slot code ys a) i) =
      actual d (forms s) (up vals i) := by
    funext e
    exact sum_congr rfl fun k hk => congrArg (· * forms s e k) (recover i k (mem_range.mp hk))
  by_contra ne
  apply clean
  refine ⟨finProdFinEquiv (a,i),?_⟩
  simp only [batch,Equiv.symm_apply_apply,eq]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  refine ⟨?_,j,sub_ne_zero.mpr hj⟩
  rw [combine_sub,← WhirJointWeights.linear,equal,sub_self]

theorem registered_lane (st : Stage data.shape.extra r h) (pos : Placement c data z r 18)
    (reg : Registered st pos) (mem : Memory) (vals : Values r)
    (eq : ∀ i v, st.rows i = some v → actual 18 (forms st) (up vals i) = sent st mem i)
    (i : Rep data) (j : Fin (z.count i)) (k : Lane data.shape.extra) :
    WhirLiftPhysical.folded c data z (WhirJointSource.physical c data z pos vals) i j k =
      clear (entry (z.rows i) j) mem k := by
  obtain ⟨e,he,rows⟩ := reg i
  obtain ⟨v,hv,hj⟩ := rows j
  have same := congrFun (eq _ v hv) (index st (e,k))
  unfold actual forms sent at same
  rw [Equiv.symm_apply_apply] at same
  simp only [hv,hj,read_entry] at same
  have weights : lane (st.query e).xs (st.query e).fit k =
      lane ((original c data).toList.take z.depth) pos.fits k := by
    generalize st.query e = q at he ⊢
    rcases q with ⟨xs,fit⟩
    change xs = _ at he
    subst xs
    rfl
  rw [weights] at same
  apply lift.injective
  exact (WhirJointWeights.at_lane _ pos.fits k (vals (pos.row i j))).symm.trans same

/-- Gamma checks only rows carrying a query. Beta checks every row,
including the cross claims of rows missing from the selected stage. -/
def active (i : Fin r) := ∃ v, s.rows i = some v

theorem resolve (st : Stage data.shape.extra r h) (pos : Placement c data z r 18)
    (reg : Registered st pos) (mem : Memory) (x : Packet r t)
    (gamma beta : K) (stage : Fin (t+1)) (installed : Installed st x gamma stage)
    {ys : Word r 19 1} {vals : Values r} {tails : Bundle r}
    (deg : ∀ i, (tails i).natDegree < 228 ∨ tails i = 0)
    (agree : Agrees main ys (up vals) tails)
    (first : ¬ WhirJointWeights.Simultaneous.bad main ys (active st) (forms st) (sent st mem) gamma)
    (second : ¬ WhirJointWeights.Simultaneous.bad main ys (fun _ => True) x.weights (x.read mem) beta)
    (equal : ∀ i, dot 18 (up vals i) (compress x.weights beta) =
      (aggregate (x.claims i) beta).read mem) :
    ∀ i : Rep data, ∀ j : Fin (z.count i), ∀ k : Lane data.shape.extra,
    WhirLiftPhysical.folded c data z (WhirJointSource.physical c data z pos vals) i j k =
      clear (entry (z.rows i) j) mem k := by
  have stages := WhirJointWeights.Simultaneous.separate main ys (fun _ => True) x.weights (x.read mem)
    deg agree (fun i _ => (equal i).trans (aggregate_eq _ _ _)) second
  have values := WhirJointWeights.Simultaneous.separate main ys (active st) (forms st) (sent st mem)
    deg agree (z := gamma)
  apply registered_lane st pos reg mem vals
  have eq : ∀ i, active st i → dot 18 (up vals i) (compress (forms st) gamma) =
      combine (sent st mem i) gamma := by
    rintro i ⟨v,hit⟩
    have stageEq := congrFun (stages i trivial) stage
    rw [actual,installed.1,Packet.read,installed.2 _ _ hit,queried_eq _ _ _ _ hit] at stageEq
    exact stageEq
  exact fun i v hit => values eq first i ⟨v,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirStageRows
