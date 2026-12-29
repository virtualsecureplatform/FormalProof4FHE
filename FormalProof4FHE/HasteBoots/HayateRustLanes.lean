module
public import FormalProof4FHE.HasteBoots.HayateRustCertificate
public import FormalProof4FHE.HasteBoots.HayateDeferredTop

@[expose] public section
/-!
# Opening slots for physical and logical answers

Keep the slot and lane supplied by the parser. The physical claims
are single entries of the batch. The logical claims use the checked
row expansion and the final three query pairs.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLanes

open HayateAtomic (F V)
open HayateGoldSix (K)
open HayateBase (up)
open HayateBatchFold (Requests)
open WhirBatchFold (Bank)
open WhirMultiProof (Raw baseValue)
open WhirProofBytes (Vec)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source sub item Fits Values expands at_index)
open HayateDeferredBytes (Layout Question)
open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredEval (low evaluate embed)
open HayateDeferredStages (Valid Slot Pos queries original ntt column forTable physical
  stages at_stage column_read)
open HayateDeferredTop (row lifted logical)
open HayateDeferredParser (dimension)
open HayateRustCertificate (FromOpening)
open WhirSharedSumcheck (dot)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {r d m ns nq w : ℕ} {p : Plan r} {req : Requests K ns m r nq w}
    {b x : Bool} {cs : Column p}
def Physical (req : Requests K ns m r nq w) (d : ℕ) (x : Bool) (qs : List Question)
    (cs : Column p) :=
  ∀ (i : ℕ) (q : Question), qs[i]? = some q →
    ∀ (k : Fin (p.layout.rows cs.table)) (l : Fin 8),
      FromOpening req d (baseValue (((cs.values[i]?).bind fun v =>
        v.val[8*k.val+l.val]?).getD 0)) (fun a => low d x q (a (p.global cs.table k)) l)

theorem stage (v : Stages p) (d : ℕ)
    (s : Fin v.length) (j : Fin v[s.val].columns.length) :
    Physical (v.request d) d v[s.val].transform v[s.val].queries v[s.val].columns[j.val] := by
  intro i q hq k l
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hq
  have cap := HayateDeferredPadding.covered v s
  let idx : Fin (v.qmax*8) := ⟨i*8+l.val,by omega⟩
  let pos : Fin (v.heights s) := v[s.val].slot j k
  apply FromOpening.opened (v.slot s pos) idx
  · exact (v.claim d s pos idx).trans (Stage.value_slot _ j k i l)
  intro a
  change dot (2^d) (embed a ((v.request d).addr (v.slot s pos)))
      ((v.request d).weights idx ((v.request d).stage (v.slot s pos))) = _
  erw [(v.address d s pos).1,(v.address d s pos).2]
  change dot (2^d) (embed a (v[s.val].address (v[s.val].slot j k)))
      (v[s.val].weight d (i*8+l.val)) = _
  erw [Stage.address_slot,Stage.weight_slot _ _ _ _ q hq]
  exact evaluate d _ q l _

theorem physical_column (v : Stages p) (d : ℕ)
    (s : Stage p) (hs : s ∈ v) (c : Column p) (hc : c ∈ s.columns) :
    Physical (v.request d) d s.transform s.queries c := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  exact stage v d ⟨i,hi⟩ ⟨j,hj⟩

def Rows (req : Requests K ns m r nq w) (d : ℕ) (x : Bool) (q : Question)
    (i : Fin p.count) (vals : Vec Raw) :=
  ∀ (k : Fin (p.layout.rows i)) (j : Fin 8),
    FromOpening req d (baseValue (item vals (8*k.val+j.val) 0))
      (fun a => low d x q (a (p.global i k)) j)

section RowsProof
variable {q : Question}

theorem Physical.rows {qs : List Question} (h : Physical req d x qs cs)
    (i : ℕ) (hq : qs[i]? = some q) (vals : Vec Raw) (hv : cs.values[i]? = some vals) :
    Rows (p := p) req d x q cs.table vals := by
  intro k l
  simpa only [hv,Option.bind_some,item] using h i q hq k l
variable {i : Fin p.count} {flat top : Vec Raw}

theorem Rows.expand (h : Rows (p := p) req d x q i flat)
    (l : Layout) (fits : Fits (p.layout.rows i) l)
    (cell : MatrixFold.Cube 3) (j : Fin 8) :
    FromOpening req d (expands l flat cell j) (fun a => lifted p a d x q i l cell j) := by
  have lt : (FlatMatrixFold.index 3 cell).val < l.2.val.length := by
    rw [fits.2.2.2.1]
    exact (FlatMatrixFold.index 3 cell).isLt
  simp only [expands,lifted,at_index _ _ _ lt]
  cases hit : l.2.val[(FlatMatrixFold.index 3 cell).val] with
  | none => exact FromOpening.fixed _
  | some k =>
    have bound := fits.2.2.2.2.1 k (hit ▸ List.getElem_mem lt)
    simp only [row,bound,↓reduceDIte]
    exact h ⟨_,bound⟩ j

theorem Rows.parent (h : Rows (p := p) req d x q i flat)
    (l : Option Layout) (fits : ∀ z ∈ l, Fits (p.layout.rows i) z)
    (ok : Values l (p.layout.rows i) q flat top) (j : Fin 8) :
    FromOpening req d (baseValue (item top j.val 0)) (fun a => logical p a d x q i l j) := by
  have last := ok.2.2.2.2
  cases l with
  | none =>
    obtain ⟨size,rfl⟩ := last
    have lt : 0 < p.layout.rows i := by omega
    simp only [logical,row,lt,↓reduceDIte]
    simpa only [Nat.mul_zero,Nat.zero_add] using h ⟨0,lt⟩ j
  | some z =>
    rw [← last j]
    exact HayateRustCertificate.fold _ _ (fun a => lifted p a d x q i z)
      (h.expand z (fits z rfl)) j

end RowsProof

theorem parent (u : Source p) (ok : Valid u b) (s : Slot u) (j : Pos u s)
    (k : Fin (queries u s).val.length) (lane : Fin 8) :
    let t := (column u s (ok.stage s) j).table
    FromOpening ((stages u ok).request (dimension b)) (dimension b)
      (baseValue (item (sub (sub (original u s) j.val) k.val) lane.val 0))
      (fun a => logical p a (dimension b) (ntt u s).isSome (queries u s).val[k.val]
        t (forTable u t) lane) := by
  intro t
  have mem := List.mem_of_getElem? (at_stage u ok s)
  obtain ⟨entry,_,checked⟩ := column_read u s (ok.stage s) j
  have claim := physical_column (stages u ok) (dimension b) _ mem _ (List.mem_of_getElem? entry)
  have hit : (column u s (ok.stage s) j).values[k.val]? =
      some (sub (sub (physical u s) j.val) k.val) := by
    have small : k.val < (sub (physical u s) j.val).val.length := by
      rw [checked.rows]
      exact k.isLt
    rw [sub,at_index _ _ _ small]
    exact List.getElem?_eq_getElem _
  refine (claim.rows k.val (List.getElem?_eq_getElem k.isLt) _ hit).parent
    (forTable u t) ?_ (checked.valid k) lane
  intro v hv
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ok.layout l hl t
/-- A logical response indexed by its table in the plan. The question is the
one that reached the PCS, and its matrix point is supplied by the caller. -/
def Served {n : ℕ} (u : Source p) (ok : Valid u b) (nttFlag : Bool)
    (t : ℕ) (pt : HayateMatrix.Point n) (v : V) : Prop :=
  ∃ (i : Fin p.count) (q : Question), i.val = t ∧
    HayateDeferredWeights.point q n 0 = pt ∧
    ∀ lane : Fin 8,
      FromOpening ((stages u ok).request (dimension b)) (dimension b) (v lane)
        (fun a => logical p a (dimension b) nttFlag q i (forTable u i) lane)

theorem serve {n : ℕ} {pt : HayateMatrix.Point n} {v : V}
    {t : ℕ} {u : Source p} (ok : Valid u b) (s : Slot u) (j : Pos u s)
    (k : Fin (queries u s).val.length) (ix : HayateDeferredStages.index u s j = t)
    (flag : (ntt u s).isSome = x)
    (point : HayateDeferredWeights.point (queries u s).val[k.val] n 0 = pt)
    (value : (fun lane : Fin 8 =>
      baseValue (item (sub (sub (original u s) j.val) k.val) lane.val 0)) = v) :
    Served u ok x t pt v := by
  refine ⟨(column u s (ok.stage s) j).table,_,ix,point,fun lane => ?_⟩
  rw [← flag,← value]
  exact parent u ok s j k lane
end
end FormalProof4FHE.HasteBoots.HayateRustLanes
