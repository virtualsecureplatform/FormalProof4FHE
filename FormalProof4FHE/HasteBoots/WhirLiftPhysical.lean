module
public import FormalProof4FHE.HasteBoots.WhirLiftTerminal
public import FormalProof4FHE.HasteBoots.WhirGamma

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftPhysical
open WhirLiftSource
open WhirPulled (Vector clear)
open MatrixFold (Cube foldFirst foldAll)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirOtp (Memory)
noncomputable section

variable {p n m : ℕ}

/-- Split off the low bits, in query order, retaining the high bits as the row address. -/
def split : (d : ℕ) → (xs : Pairs p) → Cube xs.length →
    Cube (xs.drop d).length × Cube (xs.take d).length
  | 0, _, j => (j,())
  | _+1, [], _ => ((),())
  | d+1, _ :: xs, (b,j) => ((split d xs j).1,(b,(split d xs j).2))

def flatten (d : ℕ) (xs : Pairs p)
    (t : Cube (xs.drop d).length → Cube (xs.take d).length → Vector p)
    (j : Cube xs.length) := t (split d xs j).1 (split d xs j).2

theorem by_row (d : ℕ) (xs : Pairs p)
    (t : Cube (xs.drop d).length → Cube (xs.take d).length → Vector p)
    (i : Cube (xs.drop d).length) :
    bottom d xs (flatten d xs t) i = foldAll (xs.take d) (t i) := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    cases xs with
    | nil => cases i; rfl
    | cons pair tail =>
      exact ih tail (fun j => foldFirst pair (t j)) i

theorem zero (xs : Pairs p) : foldAll xs (fun _ => 0) = 0 := by
  simp [MatrixFold.foldAll_eq_weightedEvaluation,MatrixFold.weightedEvaluation]

variable {s : Setup} (c : Chain s n m) (data : Data s) (z : Lift c data)

abbrev Physical := ∀ i : Rep data, Fin (z.count i) →
  Cube ((original c data).toList.take z.depth).length → Vector data.shape.extra

def root (i : Rep data) := data.bank.root i.val

theorem unique : Function.Injective (root data) := by
  intro i j eq
  exact Subtype.ext (i.property.symm.trans (((WhirUsedSources.shared data.bank).mpr eq).trans j.property))

variable (t : Physical c data z)
def block (i : Rep data) (r : Cube ((original c data).toList.drop z.depth).length) :=
  match z.layout i r with
  | none => fun _ => (0 : Vector data.shape.extra)
  | some j => t i j

def logical (i : Rep data) : WhirPulled.Table data.shape :=
  fun j => flatten z.depth (original c data).toList (block c data z t i)
    ((original c data).cubeEquiv j)

def tables : Tables data :=
  Function.extend (root data) (logical c data z t) (fun _ _ => 0)

def folded (i : Rep data) (j : Fin (z.count i)) :=
  foldAll ((original c data).toList.take z.depth) (t i j)

theorem rows (i : Rep data) :
    lower (original c data) z.depth (tables c data z t (root data i)) =
      expand ((original c data).toList.drop z.depth) (z.layout i) (folded c data z t i) := by
  funext r
  rw [tables,(unique data).extend_apply]
  simp only [lower,logical,Equiv.apply_symm_apply]
  rw [by_row]
  unfold block expand
  cases z.layout i r with
  | none => exact zero _
  | some j => rfl

variable (a : Memory)
theorem mismatch (h : RowError a c data z (tables c data z t)) :
    ∃ i : Rep data, ∃ j : Fin (z.count i),
      folded c data z t i j ≠ clear (entry (z.rows i) j) a := by
  obtain ⟨i,r,bad⟩ := h
  have eq := rows c data z t i
  unfold root at eq
  rw [eq] at bad
  unfold expand at bad
  cases e : z.layout i r with
  | none => simp [e] at bad
  | some j => exact ⟨i,j,by simpa [e] using bad⟩

theorem transfer (ok : WhirLiftTerminal.Transfer c data z a) (r : WhirTopFraction.Row s)
    (bad : WhirGkrTerminal.sum c r a 1 ≠ WhirGkrTerminal.expected c data r
      (WhirGkrTerminal.trueValues c data (tables c data z t))) :
    ∃ i : Rep data, ∃ j : Fin (z.count i), ∃ lane,
      folded c data z t i j lane ≠ clear (entry (z.rows i) j) a lane := by
  obtain ⟨i,j,ne⟩ := mismatch c data z t a (ok _ r bad)
  exact ⟨i,j,Function.ne_iff.mp ne⟩

open WhirGoldFour (K)
open WhirAuxLinear (trap combine combine_sub)
open InputIndexedOracle NativeTranscript ObservationReplay WhirParameters Finset
open NativeRootMessage (Digest)
open scoped Classical

/-- Each slot represents one possible physical row with all query lanes
in query-major order. Unused slots can be padded with zeros. -/
structure Batch (b h : ℕ) where
  actual : Fin b → Fin (h+1) → K
  sent : Fin b → Fin (h+1) → K

variable {b h : ℕ} (v : Batch b h)
def collision (gamma : K) := ∃ k, trap (v.actual k - v.sent k) gamma

theorem union_count {F : Type} [Field F] [Fintype F] (f : Fin b → Fin (h+1) → F) (bad : F → Prop) [DecidablePred bad]
    (witness : ∀ x, bad x → ∃ k, trap (f k) x) :
    (univ.filter bad).card ≤ b*h := by
  let part := fun k => univ.filter (trap (f k))
  have sub : univ.filter bad ⊆ univ.biUnion part := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨k,hk⟩ := witness x hx.2
    rw [mem_biUnion]
    refine ⟨k,mem_univ _,?_⟩
    unfold part
    rw [mem_filter]
    exact ⟨hx.1,hk⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (s := univ) fun k _ => WhirAuxLinear.count (f k)).trans
    (by simp)

theorem count : (univ.filter (collision v)).card ≤ b*h :=
  union_count (fun k => v.actual k - v.sent k) (collision v) (fun _ h => h)

def tag := utf8 "WHIR deferred batch gamma v1"

theorem trials {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (q : ℕ)
    (inspect : ℕ → Input → World → Execution (Batch b h))
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (WhirRowSearch.streamKey profile tag pre) = false) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (((b*h : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ pre gamma, WhirGamma.observed step start profile q tag pre u gamma →
        ∀ w, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = w) → ¬ collision w gamma :=
  WhirGamma.trials step start profile q tag inspect certified safe (fun _ => collision)
    (b*h) (fun _ => count)

theorem denominator (ok : WhirLiftTerminal.Transfer c data z a) (r : WhirTopFraction.Row s)
    (gamma : K) (clean : ¬ collision v gamma)
    (cover : ∀ i : Rep data, ∀ j : Fin (z.count i),
      ∃ k, combine (v.actual k) gamma = combine (v.sent k) gamma ∧
        ∀ lane, ∃ l, v.actual k l = WhirPulled.lift (folded c data z t i j lane) ∧
          v.sent k l = WhirPulled.lift (clear (entry (z.rows i) j) a lane)) :
    WhirGkrTerminal.sum c r a 1 = WhirGkrTerminal.expected c data r
      (WhirGkrTerminal.trueValues c data (tables c data z t)) := by
  by_contra bad
  obtain ⟨i,j,lane,ne⟩ := transfer c data z t a ok r bad
  obtain ⟨k,eq,matchLane⟩ := cover i j
  obtain ⟨l,actual,sent⟩ := matchLane lane
  apply clean
  refine ⟨k,by rw [combine_sub,eq,sub_self],l,?_⟩
  rw [Pi.sub_apply,actual,sent]
  exact sub_ne_zero.mpr (WhirPulled.lift.injective.ne ne)
end
end FormalProof4FHE.HasteBoots.WhirLiftPhysical
