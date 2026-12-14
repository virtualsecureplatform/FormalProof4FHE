module
public import FormalProof4FHE.HasteBoots.WhirStageAcceptance

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageAllocation
open WhirStageWire (Shape Book rows crosses Part claim assemble Batch terms)
open WhirStageWeights (Fits usable fits_block fits_append fits_scaled fits_joined)
open WhirOtp (wire Terms)
open WhirGoldFour (K)
open WhirAuxBuilder (Linear)
open WhirLedgerPads (register encode)
open scoped Classical
noncomputable section

variable {p r t m : ℕ} {sh : Shape} {i : Fin sh.stages.val}

/-- The two variants of an allocated record, before any challenge is drawn. -/
def Allocated (a : Part sh p r i) (j : Fin r) :=
  (a.route j).elim
    (fun ref => ∀ q, ref.off q + (sh.cells i ref.table).val ≤ usable)
    (fun ref => ref.off + 4 ≤ usable)

theorem bounded (a : Part sh p r i) (j : Fin r) (ok : Allocated a j)
    (v : (rows sh).Val) (x : (crosses sh).Val) (gamma : K) :
    Fits usable (claim a v x gamma j).terms := by
  unfold Allocated at ok
  unfold claim
  cases h : a.route j with
  | inl ref =>
    rw [h] at ok
    dsimp only [Sum.elim] at ok
    apply fits_joined
    intro e
    let idx := (WhirStageRows.index (WhirStageWire.stage a v)).symm e
    have off := ok idx.1
    have width := ref.fits
    rw [Nat.succ_mul] at width
    have lane : idx.2.val < 4+p := idx.2.isLt
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    change ref.off idx.1 + ref.row * (4+p) + idx.2.val < usable
    omega
  | inr ref =>
    rw [h] at ok
    exact fits_block ok

structure Mask where
  ts : Terms
  rhs : K
  fits : Fits usable ts

def Mask.linear (a : Mask) : Linear m where
  row := register (encode a.ts a.rhs)
  aux := by
    rw [WhirLedgerPads.decode]
    exact fun e h => a.fits e (List.mem_filter.mp h).1
  gate := by
    rw [WhirLedgerPads.decode]
    exact fun e h => False.elim (List.not_mem_nil h)

/-- The final check follows the flattened physical row cursor and stage order. -/
def mask (book : Book sh p r t) (ok : ∀ j i, Allocated (book.parts j) i)
    (off : ℕ) (cap : off + 4 ≤ usable) (v : (rows sh).Val) (x : (crosses sh).Val)
    (gamma beta : K) (coeff : Fin r → K) (rhs : K) : Mask where
  ts := wire off beta (fun i j => if h : i < r then
    (claim (book.parts j) v x gamma ⟨i,h⟩).terms else []) coeff
  rhs := rhs
  fits := by
    apply fits_append (fits_block cap)
    apply fits_joined
    intro i
    apply fits_joined
    intro j
    apply fits_scaled
    simp only [i.isLt,↓reduceDIte]
    exact bounded _ _ (ok j i) v x gamma

theorem matching (book : Book sh p r t) (ok : ∀ j i, Allocated (book.parts j) i)
    (off : ℕ) (cap : off + 4 ≤ usable) (v : (rows sh).Val) (x : (crosses sh).Val)
    (gamma beta : K) (coeff : Fin r → K) (rhs : K) (d : Batch r t)
    (start : d.offset = off) (pkt : d.pkt = assemble book v x gamma) (be : d.beta = beta) :
    (mask book ok off cap v x gamma beta coeff rhs).ts = wire d.offset d.beta (terms d) coeff := by
  rw [start,be]
  dsimp only [mask]
  apply congrArg (fun f : ℕ → Fin (t+1) → Terms => wire off beta f coeff)
  funext i j
  rw [terms,pkt]
  rfl

open WhirLookupRegistration (Setup)
open WhirLiftSource (Target Lift)
open WhirTerminalMachine (Job)
open WhirLiftTerminal (Stage)
open WhirStageLedger (Gap InLedger)

/-- Rank by representative in registry order, then by lane. -/
def rank {s : Setup} (data : WhirGkrTerminal.Data s) :
    Target data ≃ Fin (Fintype.card (Target data)) :=
  let reps := (Fintype.orderIsoFinOfCardEq (WhirLiftSource.Rep data) rfl).symm.toEquiv
  (Equiv.prodCongr reps (Equiv.refl (WhirPulled.Lane data.shape.extra))).trans
    (finProdFinEquiv.trans (finCongr (by simp [Target,WhirPulled.Lane])))

variable {br ks : Setup} {n k : ℕ} (job : Job br ks n m k)

/-- Each region starts after its multiplicity check. Extra equations may
precede the contiguous block of lift rows and the final mask check. -/
structure Space where
  left : ℕ
  right : ℕ
  leftStart : job.layout.plan.left.stage.mult.val < left
  rightStart : job.layout.plan.right.stage.mult.val < right
  leftEnd : left + Fintype.card (Target job.layout.left.data) < job.layout.plan.right.stage.loc.eqBase
  rightEnd : right + Fintype.card (Target job.layout.right.data) < n

variable (s : Space job)

theorem ordered : job.layout.plan.right.stage.loc.eqBase ≤ job.layout.plan.right.stage.mult.val := by
  have h := job.layout.plan.right.equations
  omega

def leftSlot : Fin n := ⟨s.left + Fintype.card (Target job.layout.left.data),
  s.leftEnd.trans ((ordered job).trans_lt job.layout.plan.right.stage.mult.isLt)⟩
def rightSlot : Fin n := ⟨s.right + Fintype.card (Target job.layout.right.data),s.rightEnd⟩

theorem apart : (leftSlot job s).val < s.right :=
  s.leftEnd.trans ((ordered job).trans_lt s.rightStart)

def leftAt (x : Target job.layout.left.data) : Fin n :=
  ⟨s.left + (rank _ x).val,
   (Nat.add_lt_add_left (rank _ x).isLt s.left).trans (leftSlot job s).isLt⟩

def rightAt (x : Target job.layout.right.data) : Fin n :=
  ⟨s.right + (rank _ x).val,
   (Nat.add_lt_add_left (rank _ x).isLt s.right).trans (rightSlot job s).isLt⟩

theorem beforeLeft (x : Target job.layout.left.data) :
    leftAt job s x < leftSlot job s :=
  Nat.add_lt_add_left (rank _ x).isLt s.left

theorem beforeRight (x : Target job.layout.right.data) :
    rightAt job s x < rightSlot job s :=
  Nat.add_lt_add_left (rank _ x).isLt s.right

theorem between (x : Target job.layout.right.data) :
    leftSlot job s < rightAt job s x :=
  (apart job s).trans_le (Nat.le_add_right _ _)

def positions : WhirLiftTerminal.Targets job ↪ Fin n where
  toFun := Sum.elim (leftAt job s) (rightAt job s)
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((rank _).injective
        (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))))
    · exact False.elim (((beforeLeft job s x).trans (between job s y)).ne h)
    · exact False.elim (((beforeLeft job s y).trans (between job s x)).ne h.symm)
    · exact congrArg Sum.inr ((rank _).injective
        (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))))

variable (l rmask : Mask)

def row (j : Fin n) : Linear m :=
  if j = leftSlot job s then l.linear
  else if j = rightSlot job s then rmask.linear
  else ⟨job.layout.plan.template.equations j,job.layout.plan.template.aux j,
    job.layout.plan.template.gate j⟩

def patch : Job br ks n m k :=
  let p := job.layout.plan
  let t := { p.template with
    equations := fun j => (row job s l rmask j).row
    aux := fun j => (row job s l rmask j).aux
    gate := fun j => (row job s l rmask j).gate }
  ⟨⟨{p with template := t},job.layout.left,job.layout.right⟩,job.left,job.right⟩

variable (left : Lift job.layout.plan.left job.layout.left.data)
    (right : Lift job.layout.plan.right job.layout.right.data)

def build : Stage br ks n m k where
  job := patch job s l rmask
  left := left
  right := right
  pos := positions job s
  brRows x := ⟨s.leftStart.trans_le (Nat.le_add_right _ _),
    Nat.lt_trans (beforeLeft job s x) s.leftEnd⟩
  ksRows _ := s.rightStart.trans_le (Nat.le_add_right _ _)

theorem separate : leftSlot job s < rightSlot job s :=
  (apart job s).trans_le (Nat.le_add_right _ _)

theorem installed :
    let d := build job s l rmask left right
    InLedger d l.ts l.rhs ∧ InLedger d rmask.ts rmask.rhs := by
  constructor
  · refine ⟨leftSlot job s,.inl ⟨s.leftStart.trans_le (Nat.le_add_right _ _),s.leftEnd⟩,?_,?_⟩
    · rintro ⟨x|x,h⟩
      · exact (beforeLeft job s x).ne h
      · exact (between job s x).ne' h
    · change (row job s l rmask (leftSlot job s)).row = _
      rw [row,ite_eq_left rfl]
      rfl
  · refine ⟨rightSlot job s,.inr (s.rightStart.trans_le (Nat.le_add_right _ _)),?_,?_⟩
    · rintro ⟨x|x,h⟩
      · exact ((beforeLeft job s x).trans (separate job s)).ne h
      · exact (beforeRight job s x).ne h
    · change (row job s l rmask (rightSlot job s)).row = _
      rw [row,ite_eq_right (separate job s).ne',ite_eq_left rfl]
      rfl

theorem untouched (i : Fin n) (hl : i ≠ leftSlot job s) (hr : i ≠ rightSlot job s) :
    (patch job s l rmask).layout.plan.template.equations i = job.layout.plan.template.equations i := by
  change (row job s l rmask i).row = _
  rw [row,ite_eq_right hl,ite_eq_right hr]

theorem retained (i : Fin n) (hl : i ≠ leftSlot job s) (hr : i ≠ rightSlot job s)
    (gap : Gap (build job s l rmask left right) i)
    (outside : ¬ ∃ t, positions job s t = i) :
    (WhirMultiplicity.circuit (WhirGkrCircuit.spec (WhirTerminalCircuit.built
      (WhirLiftTerminal.fill (build job s l rmask left right)).layout))).equations i =
        job.layout.plan.template.equations i :=
  (WhirStageLedger.installed _ i gap outside).trans (untouched job s l rmask i hl hr)

end
end FormalProof4FHE.HasteBoots.WhirStageAllocation
