module
public import FormalProof4FHE.HasteBoots.WhirStageReader
public import FormalProof4FHE.HasteBoots.NativeGoldInverse

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageSerde

open WhirStageWire InputIndexedOracle NativeTranscript
open WhirMultiProof (Raw Quartic raw baseValue)
open NativeGoldInverse (canonical)
open NativeUsizeMessage (Usize)

/-- Encode the actual vector length as a native word. -/
def vector {A : Type} (f : A → Input) (xs : List A) : Input :=
  NativeUsizeMessage.encodeWord (BitVec.ofNat 64 xs.length) ++ xs.flatMap f

def get {A : Type} [Inhabited A] (xs : List A) (i : ℕ) := xs[i]?.getD default

theorem vector_eq {A : Type} [Inhabited A] (f : A → Input) (xs : List A) (n : Usize)
    (len : xs.length = n.val) (c : Fin n.val → Codec) (v : ∀ i, (c i).Val)
    (each : ∀ i, f (get xs i.val) = (c i).write (v i)) :
    vector f xs = (vec n c).write v := by
  have hn : (BitVec.ofNat 64 xs.length).toFin = n :=
    Fin.ext ((Nat.mod_eq_of_lt (len.trans_lt n.isLt)).trans len)
  have body : xs.map f = List.ofFn fun i => (c i).write (v i) := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_ofFn]
      have h := each ⟨i,by simpa only [List.length_ofFn] using hj⟩
      rw [get,List.getElem?_eq_getElem (by simpa using hi),Option.getD_some] at h
      exact h
  rw [vector,NativeUsizeMessage.encodeWord_eq,hn,List.flatMap_def,body]
  rfl

abbrev RowList := List (List (List (List Raw)))
abbrev CrossList := List (List Quartic)

variable (sh : Shape) (rs : RowList) (cs : CrossList)

structure RowsFit : Prop where
  stages : rs.length = sh.stages.val
  tables : ∀ i, (get rs i.val).length = (sh.tables i).val
  queries : ∀ i (j : Fin (sh.tables i).val),
    (get (get rs i.val) j.val).length = (sh.queries i).val
  cells : ∀ i j (q : Fin (sh.queries i).val),
    (get (get (get rs i.val) j.val) q.val).length = (sh.cells i j).val

structure CrossFit : Prop where
  missing : cs.length = sh.missing.val
  counts : ∀ i, (get cs i.val).length = (sh.counts i).val

def rowValues : (rows sh).Val := fun i j q k =>
  canonical (get (get (get (get rs i.val) j.val) q.val) k.val)

def crossValues : (crosses sh).Val := fun i j => get (A := Quartic) (get cs i.val) j.val

def rowBytes := vector (vector (vector (vector (fun x => raw (canonical x))))) rs
def crossBytes := vector (vector (fun x => vector raw (List.ofFn x))) cs

theorem row_bytes (fit : RowsFit sh rs) :
    rowBytes rs = (rows sh).write (rowValues sh rs) := by
  unfold rowBytes rows
  apply vector_eq _ _ _ fit.stages
  intro i
  apply vector_eq _ _ _ (fit.tables i)
  intro j
  apply vector_eq _ _ _ (fit.queries i j)
  intro q
  apply vector_eq _ _ _ (fit.cells i j q)
  intro k
  rfl

theorem cross_bytes (fit : CrossFit sh cs) :
    crossBytes cs = (crosses sh).write (crossValues sh cs) := by
  unfold crossBytes crosses
  apply vector_eq _ _ _ fit.missing
  intro i
  apply vector_eq _ _ _ (fit.counts i)
  intro j
  simp only [vector,List.length_ofFn,NativeUsizeMessage.encodeWord_eq]
  rfl

theorem row_frame (fit : RowsFit sh rs) :
    parseFrame (rows sh) rowTag (TranscriptFrame.encode ⟨1,rowTag,rowBytes rs⟩) =
      some (rowValues sh rs) :=
  (parseFrame_iff _ _ _ _).mpr (by rw [row_bytes sh rs fit]; rfl)

theorem cross_frame (fit : CrossFit sh cs) :
    parseFrame (crosses sh) crossTag (TranscriptFrame.encode ⟨1,crossTag,crossBytes cs⟩) =
      some (crossValues sh cs) :=
  (parseFrame_iff _ _ _ _).mpr (by rw [cross_bytes sh cs fit]; rfl)

theorem row_field (i j q k) :
    baseValue (rowValues sh rs i j q k) =
      baseValue (get (get (get (get rs i.val) j.val) q.val) k.val) :=
  NativeGoldInverse.canonical_value _

theorem present {A : Type} [Inhabited A] {xs : List A} {n : ℕ}
    (len : xs.length = n) (i : Fin n) : xs[i.val]? = some (get xs i.val) := by
  rw [get,List.getElem?_eq_getElem (i.isLt.trans_eq len.symm),Option.getD_some]

/-- No default element is used at an admitted row index. -/
theorem row_at (fit : RowsFit sh rs) (i j q k) :
    (do let tables ← rs[i.val]?
        let queries ← tables[j.val]?
        let cells ← queries[q.val]?
        let x ← cells[k.val]?
        pure (canonical x)) = some (rowValues sh rs i j q k) := by
  simp [present fit.stages i,present (fit.tables i) j,
    present (fit.queries i j) q,present (fit.cells i j q) k,rowValues]

theorem cross_at (fit : CrossFit sh cs) (i j) :
    (do let vals ← cs[i.val]?
        vals[j.val]?) = some (crossValues sh cs i j) := by
  simp [present fit.missing i,crossValues]
  exact present (fit.counts i) j

/-- Only the lengths of the leading bytes and gamma exchange matter
for the two frame positions. No distribution on those bytes is needed. -/
def input (head exchange rest : Input) :=
  ((head ++ TranscriptFrame.encode ⟨1,rowTag,rowBytes rs⟩) ++ exchange) ++
    TranscriptFrame.encode ⟨1,crossTag,crossBytes cs⟩ ++ rest

open WhirStageReader (Spec gpSize bpSize parseStages)
variable {p r : ℕ} (spec : Spec p r) (pr : NativeRootMessage.Digest)
    (head exchange rest : Input) (rowsOk : RowsFit spec.shape rs) (crossOk : CrossFit spec.shape cs)
    (start : head.length = spec.headBytes)
    (stride : exchange.length = WhirRowReplay.stride pr WhirLiftPhysical.tag)

include rowsOk crossOk start stride in
theorem parse_input :
    parseStages spec pr (input rs cs head exchange rest) =
      some (rowValues spec.shape rs,crossValues spec.shape cs) := by
  let a := rowFrame spec.shape (rowValues spec.shape rs)
  let b := crossFrame spec.shape (crossValues spec.shape cs)
  have left : (head ++ a).length = gpSize spec := by
    rw [List.length_append,start]
    exact congrArg _ (frame_length _ _ _)
  have mid : (head ++ a ++ exchange).length =
      gpSize spec + WhirRowReplay.stride pr WhirLiftPhysical.tag := by
    rw [List.length_append,left,stride]
  have right : (head ++ a ++ exchange ++ b).length = bpSize spec pr := by
    rw [List.length_append,mid]
    exact congrArg _ (frame_length _ _ _)
  rw [input,row_bytes _ _ rowsOk,cross_bytes _ _ crossOk]
  change parseStages spec pr (head ++ a ++ exchange ++ b ++ rest) = _
  have cut : (head ++ a ++ exchange ++ b ++ rest).take (gpSize spec) = head ++ a := by
    rw [← left,List.append_assoc (head ++ a ++ exchange),List.append_assoc (head ++ a),List.take_left]
  rw [parseStages,cut,← right,List.take_left,← mid,← start,List.drop_left,List.drop_left]
  unfold a b rowFrame crossFrame
  rw [(parseFrame_iff _ _ _ _).mpr rfl,(parseFrame_iff _ _ _ _).mpr rfl]
  rfl

include rowsOk crossOk start stride in
theorem packet :
    let xs := input rs cs head exchange rest
    (WhirStageReader.read spec pr xs).pkt =
      assemble spec.book (rowValues spec.shape rs) (crossValues spec.shape cs) (spec.gamma xs) :=
  WhirStageReader.checkedPacket spec pr _ _ _
    (parse_input rs cs spec pr head exchange rest rowsOk crossOk start stride)


/-- Length equality must precede zip, since zip alone ignores extra inputs. -/
def checkZip {A B : Type} (f : A → B → Bool) (xs : List A) (ys : List B) :=
  xs.length == ys.length && (List.zipWith f xs ys).all id

theorem zip_ok {A B : Type} [Inhabited A] {n : ℕ} {f : A → B → Bool}
    {xs : List A} {ys : Fin n → B} (pass : checkZip f xs (List.ofFn ys) = true) :
    xs.length = n ∧ ∀ i, f (get xs i.val) (ys i) = true := by
  simp only [checkZip,Bool.and_eq_true,beq_iff_eq,List.length_ofFn] at pass
  refine ⟨pass.1,fun i => ?_⟩
  have hi : i.val < (List.zipWith f xs (List.ofFn ys)).length := by simp [pass.1]
  have hit := List.all_eq_true.mp pass.2 _ (List.getElem_mem hi)
  rw [id,List.getElem_zipWith,List.getElem_ofFn] at hit
  rw [get,List.getElem?_eq_getElem (i.isLt.trans_eq pass.1.symm),Option.getD_some]
  exact hit

abbrev Blocks := List (List (ℕ × ℕ))
def rowCheck : RowList → Blocks → Bool :=
  checkZip (checkZip fun vs b => vs.length == b.1 && vs.all (fun v => v.length == b.2))

def crossCheck : CrossList → List (ℕ × ℕ) → Bool :=
  checkZip fun vs b => vs.length == b.1

def rowPlan := List.ofFn fun i =>
  List.ofFn fun j => ((sh.queries i).val,(sh.cells i j).val)
def crossPlan := List.ofFn fun i => ((sh.counts i).val,4)

theorem row_checked (ok : rowCheck rs (rowPlan sh) = true) : RowsFit sh rs := by
  have ⟨len,stage⟩ := zip_ok (show checkZip _ rs (rowPlan sh) = true from ok)
  have table := fun i => zip_ok (stage i)
  refine ⟨len,fun i => (table i).1,?_,?_⟩
  · intro i j
    have h := (table i).2 j
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  · intro i j q
    have h := (table i).2 j
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hn,all⟩ := h
    have bound : q.val < (get (get rs i.val) j.val).length :=
      q.isLt.trans_eq hn.symm
    have hit := List.all_eq_true.mp all _ (List.getElem_mem bound)
    rw [get,List.getElem?_eq_getElem bound,Option.getD_some]
    exact beq_iff_eq.mp hit

theorem cross_checked (ok : crossCheck cs (crossPlan sh) = true) : CrossFit sh cs := by
  have ⟨len,all⟩ := zip_ok (show checkZip _ cs (crossPlan sh) = true from ok)
  exact ⟨len,fun i => beq_iff_eq.mp (all i)⟩

end FormalProof4FHE.HasteBoots.WhirStageSerde
