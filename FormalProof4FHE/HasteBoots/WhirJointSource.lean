module
public import FormalProof4FHE.HasteBoots.WhirJointList

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointSource
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirGkrTree (full Identity)
open WhirPulled (Shape Lane lift clear)
open WhirLiftSource (Lift Rep original entry)
open WhirLiftPhysical (Physical split root logical tables folded)
open WhirJointList (Domain Bundle Word Rows slot decoded Agrees)
open WhirGkrBooks (Book Words Schema fromCache Conclusion schema)
open WhirDeltaParent (Parent)
open WhirMultiProof (Cache)
open MatrixFold (Cube)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {s : Setup} {n m r h q α β : ℕ}

abbrev Pointer (r h : ℕ) := Option (Fin r × Fin (2^h))
abbrev Layout (s : Setup) (r h : ℕ) := Digest → Cube (s.layers+1) → Pointer r h
abbrev Values (r : ℕ) := Fin r → ℕ → Goldilocks

def load (v : Rows r) : Pointer r h → K
  | none => 0
  | some (i,j) => v i j.val

def up (v : Values r) : Rows r := fun i j => lift (v i j)

def source (sh : Shape n) (u : Cube n) : Cube sh.vars × Lane sh.extra :=
  let e : sh.bits + sh.vars = n := (Nat.add_comm _ _).trans sh.size
  let v := LookupSourceFlattening.split (c := sh.bits) (row := sh.vars) (e.symm ▸ u)
  (v.2,(ExtensionQuery.nativeLanes sh.width).symm v.1)

theorem full_at (sh : Shape n) (t : WhirPulled.Table sh) (u : Cube n) :
    full sh t u = lift (t (source sh u).1 (source sh u).2) := by
  revert t u
  rcases sh with ⟨b,p,v,w,e⟩
  have size : b+v = n := (Nat.add_comm _ _).trans e
  cases size
  intros
  rfl

/-- The low row variables follow the lane bits in native scalar order. -/
def offset {a p : ℕ} (fit : 2^a * (4+p) ≤ 2^h) (u : Cube a) (l : Lane p) : Fin (2^h) :=
  ⟨(FlatMatrixFold.index a u).val * (4+p) + l.val,by
    have lt := Nat.mul_le_mul_right (4+p) (FlatMatrixFold.index a u).isLt
    rw [Nat.succ_mul] at lt
    omega⟩

variable (c : Chain s n m) (d : Data s) (z : Lift c d)

abbrev Low := ((original c d).toList.take z.depth).length
structure Placement (r h : ℕ) where
  row : ∀ i : Rep d, Fin (z.count i) → Fin r
  fits : 2^(Low c d z) * (4+d.shape.extra) ≤ 2^h

variable (pos : Placement c d z r h)
def point (i : Rep d) (u : Cube (s.layers+1)) : Pointer r h :=
  let pair := source d.shape u
  let b := split z.depth (original c d).toList ((original c d).cubeEquiv pair.1)
  (z.layout i b.1).map fun j => (pos.row i j,offset pos.fits b.2 pair.2)

def physical (v : Values r) : Physical c d z :=
  fun i j u l => v (pos.row i j) (offset pos.fits u l).val

theorem scalar (v : Values r) (i : Rep d) (u : Cube (s.layers+1)) :
    load (up v) (point c d z pos i u) =
      full d.shape (logical c d z (physical c d z pos v) i) u := by
  rw [full_at]
  simp only [point,logical,WhirLiftPhysical.flatten,WhirLiftPhysical.block]
  cases z.layout i (split z.depth (original c d).toList
    ((original c d).cubeEquiv (source d.shape u).1)).1 with
  | none => exact (map_zero lift).symm
  | some j => rfl

def Fits (layout : Layout s r h) := ∀ i : Rep d, layout (root d i) = point c d z pos i

variable (code : Domain α β (2^h + q))
def candidates (layout : Layout s r h) (ys : Word r α β) (i : WhirJointList.Slot α β) : Words s :=
  fun digest u => load (decoded h (slot code ys i)) (layout digest u)

theorem included (layout : Layout s r h) (fits : Fits c d z pos layout)
    (ys : Word r α β) (v : Values r) (tail : Bundle r)
    (deg : ∀ i, (tail i).natDegree < q ∨ tail i = 0)
    (agree : Agrees code ys (up v) tail) :
    ∃ l, ∀ i : Rep d, candidates code layout ys l (root d i) =
      full d.shape (logical c d z (physical c d z pos v) i) := by
  obtain ⟨l,recover⟩ := WhirJointList.recovered code ys (up v) tail deg agree
  refine ⟨l,?_⟩
  intro i
  funext u
  rw [candidates,fits i,← scalar c d z pos v i u]
  cases point c d z pos i u with
  | none => rfl
  | some pair => exact recover pair.1 _ pair.2.isLt


open WhirGkrExecution (muTag alphaTag rhoTag)
open WhirGkrTape (head)
open WhirGkrBooks (Located)
open WhirCacheAgreement (oldAt Commitments)
open WhirMerkleCache (cache)
open WhirOtp (Memory)

variable (desc : Parent → Schema s) (layout : Parent → Layout s r h)
    (words : Parent → Cache → Word r α β)

def book : Book s (LiftWhirAndGkr.bjListSize α β) :=
  fromCache desc fun p old => candidates code (layout p) (words p old)

variable {S R : Type} {pr : Digest} {step : S → OracleMachine.Command S R} {start : S}
    {budget index : ℕ} {w : World} {comm : Commitments} {a aux : Memory}

def Stable (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (budget : ℕ) (w : World) (p : Parent) (first post : Input) :=
  ∀ tag ∈ [muTag,alphaTag,rhoTag], ∀ xs : Input, head c first <+: xs → xs <+: post →
    words p (oldAt step start budget pr tag xs w) = words p (cache step start budget w)

theorem reduce (result : Conclusion pr (book code desc layout words)
    step start budget index w comm c d z a aux) :
    ∃ p first post, Located pr step start budget index w comm c p first post ∧
      ∀ pos : Placement c d z r h, ∀ (v : Values r) (tail : Bundle r),
      desc p = schema d → Fits c d z pos (layout p) →
      Stable c words pr step start budget w p first post →
      (∀ i, (tail i).natDegree < q ∨ tail i = 0) →
      Agrees code (words p (cache step start budget w)) (up v) tail →
      ¬ Identity c d (tables c d z (physical c d z pos v)) a aux →
      ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
        folded c d z (physical c d z pos v) i j lane ≠ clear (entry (z.rows i) j) a lane := by
  obtain ⟨p,first,post,loc,good⟩ := WhirGkrBooks.cached_source desc
    (fun p old => candidates code (layout p) (words p old)) result
  refine ⟨p,first,post,loc,?_⟩
  intro placement v tail hs hl stable deg agree
  apply good _ hs
  intro tag mem xs lo hi
  rw [stable tag mem xs lo hi]
  exact included c d z placement code _ hl _ v tail deg agree

end
end FormalProof4FHE.HasteBoots.WhirJointSource
