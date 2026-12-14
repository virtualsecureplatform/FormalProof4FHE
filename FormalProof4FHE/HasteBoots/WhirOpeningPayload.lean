module
public import FormalProof4FHE.HasteBoots.WhirRankedQueries

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOpeningPayload
open WhirMultiProof (Raw Quartic)
open WhirProofProgram (Base base)
open WhirProofRounds (Opening authenticate)
open WhirGroupSlots (Info Table Row)
open WhirCacheAgreement (Commitments)
open NativeRootMessage (Digest)
open WhirRankedQueries (ranked correct)
open WhirForkExecution (Passed)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {A : Type} {n num : ℕ}

def encode (xs : List (Fin n → A)) : List (List A) := xs.map List.ofFn

def Shape (n num : ℕ) (xs : List (List A)) :=
  xs.length = num ∧ ∀ x ∈ xs, x.length = n

/-- Accept exactly the outer count and every inner length, including
the empty case. No padding is performed. -/
def decode (n num : ℕ) (xs : List (List A)) : Option (List (Fin n → A)) :=
  if h : xs.length = num ∧ ∀ x ∈ xs, x.length = n then
    some (xs.attach.map fun x => fun j : Fin n =>
      x.val[j.val]'(by rw [h.2 _ x.property]; exact j.isLt))
  else none

theorem accepted (xs : List (List A)) :
    (decode n num xs).isSome = true ↔ Shape n num xs := by
  unfold decode Shape
  split <;> simp_all

theorem encode_decode {xs : List (List A)} {out : List (Fin n → A)}
    (h : decode n num xs = some out) :
    encode out = xs ∧ out.length = num := by
  unfold decode at h
  split at h
  next ok =>
    obtain rfl := Option.some.inj h
    refine ⟨?_,by simp [ok.1]⟩
    unfold encode
    rw [List.map_map]
    refine Eq.trans (b := xs.attach.map Subtype.val) ?_ (by simp)
    apply List.map_congr_left
    intro x _
    exact List.ext_getElem (by simp [ok.2 _ x.property]) (by intros; simp)
  next => contradiction

theorem decode_encode (xs : List (Fin n → A)) :
    decode n xs.length (encode xs) = some xs := by
  unfold decode encode
  split
  next ok =>
    congr 1
    apply List.ext_getElem
    · simp
    · intro i _ _
      funext j
      simp
  next no => simp at no

structure Payload where
  blocks : List (List (List Raw))
  masks : List (List Raw)
  paths : List (List Digest)
  maskPath : List Digest

def payload (b : Base) : Payload :=
  ⟨List.ofFn (fun r => encode (b.rows r)),encode b.masks,b.paths,b.maskPath⟩

def Valid (num : ℕ) (p : Payload) :=
  p.blocks.length = 4 ∧ (∀ xs ∈ p.blocks, Shape 4 num xs) ∧ Shape 16 num p.masks

theorem typed {p : Payload} (h : Valid num p) :
    ∃ b : Base, payload b = p ∧ (∀ r, (b.rows r).length = num) ∧ b.masks.length = num := by
  obtain ⟨size,rows,mask⟩ := h
  let xs := fun r : Row => p.blocks[r.val]'(by rw [size]; exact r.isLt)
  have each (r : Row) : ∃ v, decode 4 num (xs r) = some v :=
    Option.isSome_iff_exists.mp ((accepted _).mpr (rows _ (List.getElem_mem _)))
  choose v hv using each
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp ((accepted _).mpr mask)
  refine ⟨⟨v,m,p.paths,p.maskPath⟩,?_,fun r => (encode_decode (hv r)).2,(encode_decode hm).2⟩
  have eq : List.ofFn (fun r => encode (v r)) = p.blocks := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi _
      rw [List.getElem_ofFn]
      exact (encode_decode (hv _)).1
  simp only [payload,eq,(encode_decode hm).1]

theorem shape_encode (xs : List (Fin n → A)) :
    Shape n num (encode xs) ↔ xs.length = num := by
  simp [Shape,encode]

theorem valid_iff (p : Payload) : Valid num p ↔
    ∃ b : Base, payload b = p ∧ (∀ r, (b.rows r).length = num) ∧ b.masks.length = num := by
  refine ⟨typed,?_⟩
  rintro ⟨b,rfl,rows,mask⟩
  refine ⟨by simp [payload],?_,(shape_encode _).mpr mask⟩
  intro xs h
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp h
  exact (shape_encode _).mpr (rows r)

theorem encode_inj (xs ys : List (Fin n → A)) (eq : encode xs = encode ys) : xs = ys := by
  have len : xs.length = ys.length := by simpa [encode] using congrArg List.length eq
  have h := decode_encode xs
  rw [len,eq,decode_encode] at h
  exact (Option.some.inj h).symm

theorem injective : Function.Injective payload := by
  rintro ⟨r,m,p,q⟩ ⟨r',m',p',q'⟩ eq
  simp only [payload,Payload.mk.injEq,List.ofFn_inj] at eq
  obtain ⟨er,em,rfl,rfl⟩ := eq
  have rows : r = r' := funext fun i => encode_inj _ _ (congrFun er i)
  rw [rows,encode_inj m m' em]

variable {w : World} {log : List Observation} {draws : List ℕ}

theorem accepted_rows {d : Info} {c : Commitments} {root : Digest} {t : Table} {b : Base}
    (pass : Passed w log (base d c root t (ranked draws).unique b) ()) :
    Valid (ranked draws).unique.length (payload b) := by
  obtain ⟨rows,rest⟩ := WhirProofProgram.ensured w pass
  obtain ⟨_,_,mask⟩ := WhirForkExecution.split rest
  exact (valid_iff _).mpr ⟨b,rfl,rows,(WhirProofProgram.ensured w mask).1⟩

theorem read_rows {d : Info} {c : Commitments} {root : Digest} {t : Table} {b : Base}
    (pass : Passed w log (base d c root t (ranked draws).unique b) ())
    (i : Fin draws.length) (r : Row) :
    ((payload b).blocks[r.val]?.bind fun row => row[(ranked draws).rank i]?) =
        some (List.ofFn (b.blocks (ranked draws).unique r draws[i])) ∧
      (payload b).masks[(ranked draws).rank i]? =
        some (List.ofFn (b.mask (ranked draws).unique draws[i])) := by
  obtain ⟨rows,mask⟩ := WhirRankedQueries.rows (correct _) pass i
  have atRow : (payload b).blocks[r.val]? = some (encode (b.rows r)) := by
    simp only [payload,List.getElem?_ofFn,r.isLt,↓reduceDIte,Fin.eta]
  rw [atRow,Option.bind_some]
  simp only [payload,encode,List.getElem?_map,rows,mask,Option.map_some,and_self]

theorem read_extension {ctx root : Digest} {round b k : ℕ} {op : Opening k}
    (pass : Passed w log (authenticate ctx root round b (ranked draws).unique op) ())
    (i : Fin draws.length) :
    Shape (2^k) (ranked draws).unique.length (encode op.blocks) ∧
    (encode op.blocks)[(ranked draws).rank i]? =
      some (List.ofFn (WhirProofRounds.values op (ranked draws).unique draws[i])) := by
  refine ⟨(shape_encode _).mpr (WhirProofProgram.ensured w pass).1,?_⟩
  rw [encode,List.getElem?_map,WhirRankedQueries.extension (correct _) pass i]
  rfl

/-- The four adjacent Rust slices of the flat mask column are the
four basis lanes used by the authenticated mask word. -/
theorem slice (xs : Fin 16 → Raw) (d : Fin 4) :
    ((List.ofFn xs).drop (d.val * 4)).take 4 =
      List.ofFn (fun j : Fin 4 => xs ⟨d.val * 4 + j.val,by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro j _ _
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]

theorem mask_lane {d : Info} {c : Commitments} {root : Digest} {t : Table} {b : Base}
    (pass : Passed w log (base d c root t (ranked draws).unique b) ())
    (i : Fin draws.length) (lane : Fin 4) :
    ((payload b).masks[(ranked draws).rank i]?.map fun xs =>
      (xs.drop (lane.val * 4)).take 4) =
        some (List.ofFn (WhirOpeningRows.lanes (b.mask (ranked draws).unique) draws[i] lane)) := by
  rw [(read_rows pass i 0).2,Option.map_some,slice]
  rfl

/-- Parse the four shared base openings after field decoding. Path
counts and their contents are checked separately by the verifier. -/
def parse (num : ℕ) (p : Payload) : Option Base :=
  match p.blocks with
  | [a,b,c,d] =>
    (decode 4 num a).bind fun x =>
    (decode 4 num b).bind fun y =>
    (decode 4 num c).bind fun z =>
    (decode 4 num d).bind fun v =>
    (decode 16 num p.masks).bind fun m =>
    some ⟨![x,y,z,v],m,p.paths,p.maskPath⟩
  | _ => none

theorem parsed {p : Payload} {b : Base} (h : parse num p = some b) :
    payload b = p ∧ (∀ r, (b.rows r).length = num) ∧ b.masks.length = num := by
  unfold parse at h
  split at h
  next a c d e rows =>
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨x,hx,y,hy,z,hz,v,hv,m,hm,rfl⟩ := h
    obtain ⟨ex,lx⟩ := encode_decode hx
    obtain ⟨ey,ly⟩ := encode_decode hy
    obtain ⟨ez,lz⟩ := encode_decode hz
    obtain ⟨ev,lv⟩ := encode_decode hv
    obtain ⟨em,lm⟩ := encode_decode hm
    refine ⟨?_,?_,lm⟩
    · have eq : List.ofFn (fun r : Row => encode (![x,y,z,v] r)) = p.blocks := by
        rw [rows,← ex,← ey,← ez,← ev]
        rfl
      simp only [payload,eq,em]
    · intro r
      fin_cases r
      · exact lx
      · exact ly
      · exact lz
      · exact lv
  next => contradiction

theorem parse_payload (b : Base) (rows : ∀ r, (b.rows r).length = num)
    (mask : b.masks.length = num) : parse num (payload b) = some b := by
  have row (r : Row) : decode 4 num (encode (b.rows r)) = some (b.rows r) := by
    rw [← rows r,decode_encode]
  have ms : decode 16 num (encode b.masks) = some b.masks := by rw [← mask,decode_encode]
  have eq : (payload b).blocks =
      [encode (b.rows 0),encode (b.rows 1),encode (b.rows 2),encode (b.rows 3)] := rfl
  have all : (![b.rows 0,b.rows 1,b.rows 2,b.rows 3] : Row → _) = b.rows := by
    funext r
    fin_cases r <;> rfl
  rw [parse,eq]
  simp only [payload,row,ms,Option.bind_some,all]

theorem parse_iff (p : Payload) : (parse num p).isSome = true ↔ Valid num p := by
  rw [Option.isSome_iff_exists,valid_iff]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,parsed h⟩
  · rintro ⟨b,rfl,rows,mask⟩
    exact ⟨b,parse_payload b rows mask⟩

def verifyBase (d : Info) (c : Commitments) (root : Digest) (t : Table) (js : List ℕ)
    (p : Payload) : WhirForkExecution.Check Unit :=
  match parse js.length p with
  | some b => base d c root t js b
  | none => .pure none

theorem base_iff (d : Info) (c : Commitments) (root : Digest) (t : Table) (js : List ℕ)
    (p : Payload) :
    Passed w log (verifyBase d c root t js p) () ↔
      ∃ b, payload b = p ∧ Passed w log (base d c root t js b) () := by
  constructor
  · unfold verifyBase
    split
    next b h => exact fun pass => ⟨b,(parsed h).1,pass⟩
    next =>
      intro pass
      have bad : (none : Option Unit) = some () := pass.1
      contradiction
  · rintro ⟨b,rfl,pass⟩
    obtain ⟨rows,rest⟩ := WhirProofProgram.ensured w pass
    obtain ⟨_,_,mask⟩ := WhirForkExecution.split rest
    rwa [verifyBase,parse_payload b rows (WhirProofProgram.ensured w mask).1]

def verifyExt (ctx root : Digest) (round b k : ℕ) (js : List ℕ)
    (blocks : List (List Quartic)) (path : List Digest) : WhirForkExecution.Check Unit :=
  match decode (2^k) js.length blocks with
  | some xs => authenticate ctx root round b js (k := k) ⟨xs,path⟩
  | none => .pure none

theorem ext_iff (ctx root : Digest) (round b k : ℕ) (js : List ℕ)
    (blocks : List (List Quartic)) (path : List Digest) :
    Passed w log (verifyExt ctx root round b k js blocks path) () ↔
      ∃ op : Opening k, encode op.blocks = blocks ∧ op.path = path ∧
        Passed w log (authenticate ctx root round b js op) () := by
  constructor
  · unfold verifyExt
    split
    next xs h => exact fun pass => ⟨⟨xs,path⟩,(encode_decode h).1,rfl,pass⟩
    next =>
      intro pass
      have bad : (none : Option Unit) = some () := pass.1
      contradiction
  · rintro ⟨⟨xs,aux⟩,rfl,rfl,pass⟩
    have size : xs.length = js.length := (WhirProofProgram.ensured w pass).1
    have eq : decode (2^k) js.length (encode xs) = some xs := by rw [← size,decode_encode]
    unfold verifyExt
    simp only [eq]
    exact pass

end
end FormalProof4FHE.HasteBoots.WhirOpeningPayload
