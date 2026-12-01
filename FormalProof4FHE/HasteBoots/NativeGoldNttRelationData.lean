module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFold
@[expose] public section

/-! Literal local folded-transform checks and source obligations. Native
field equality compares canonical residues, while transcript payloads and
packed folds retain their raw words. Compression uses base-field Lagrange
challenge pairs; row variables append diagonal matrix pairs. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRelationData
open NativeGoldNttRelationWire (Shape Proof coefficientVariables rowVariables log)
open NativeFieldRepresentation (GoldWord goldCanonical)
open NativeLookupRequestWire (Row Table)
open NativePrefixCodec (Vector)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldBlockCode (Tables)

def vector {A : Type} (items : List A) : Option (Vector A) :=
  if fits : items.length < 2^64 then some ⟨items,fits⟩ else none

def dimensions (shape : Shape) (proof : Proof) : Bool :=
  decide (proof.coefficients.val.length = shape.width.val ∧ proof.evaluations.val.length = shape.width.val) &&
    (proof.coefficients.val++proof.evaluations.val).all (fun row => decide (row.val.length = shape.polynomialSize.val))

def checkRows (log : ℕ) (root : NativeGoldSolinas.Word) : List Row → List Row → Bool
  | [],[] => true
  | co::cs,ev::es => match NativeGoldNtt.forward log root co.val with
      | none => false
      | some expected => decide (expected.map goldCanonical = ev.val.map goldCanonical) && checkRows log root cs es
  | _,_ => false

def check (tables : Tables) (shape : Shape) (proof : Proof) : Bool :=
  if dimensions shape proof then
    match tables.load (log shape.polynomialSize.val) with
    | none => false
    | some root => checkRows (log shape.polynomialSize.val) root proof.coefficients.val proof.evaluations.val
  else false

def identity (width : ℕ) (scalar : GoldWord) : Option NativeGoldMatrix.Matrix :=
  NativeGoldMatrix.checked width ((List.ofFn (fun i : Fin width =>
    List.ofFn (fun j : Fin width => if i = j then scalar else 0))).flatten)
def rowPair (width : ℕ) (point : GoldWord) : Option Pair :=
  (identity width (NativeGoldArithmetic.sub 1 point)).bind (fun zero =>
    (identity width point).map (fun one => ⟨zero,one⟩))
def sourceQuery (shape : Shape) (compression : List Pair) (point : List GoldWord) : Option NativeGoldPcsWire.Query :=
  (point.mapM (rowPair shape.width.val)).bind (fun tail => NativeGoldPcsWire.fromPairs (compression++tail))
def compressedValue (shape : Shape) (compression : List Pair) (values : Row) : Option Row :=
  (NativeGoldPackedFold.evaluate ⟨coefficientVariables shape,shape.width.val,values.val⟩ compression).bind vector

def rowPoints (shape : Shape) (values : List GoldWord) : Option (List (List GoldWord)) :=
  if values.length = shape.width.val*rowVariables shape then
    some ((List.range shape.width.val).map (fun i => (values.drop (i*rowVariables shape)).take (rowVariables shape)))
  else none

structure Obligations where
  queries : Vector NativeGoldPcsWire.Query
  coefficients : Table
  evaluations : Table

def prepare (shape : Shape) (proof : Proof) (points : List (List GoldWord)) (compression : List Pair) : Option Obligations :=
  (points.mapM (sourceQuery shape compression)).bind (fun queries =>
    (vector queries).bind (fun queries =>
      (proof.coefficients.val.mapM (compressedValue shape compression)).bind (fun coefficients =>
        (vector coefficients).bind (fun coefficients =>
          (proof.evaluations.val.mapM (compressedValue shape compression)).bind (fun evaluations =>
            (vector evaluations).map (fun evaluations => ⟨queries,coefficients,evaluations⟩))))))

theorem vector_spec {A : Type} (items : List A) (out : Vector A) (computed : vector items = some out) : out.val = items := by
  unfold vector at computed
  split at computed
  · cases Option.some.inj computed
    rfl
  · contradiction

theorem mapM_related {A B : Type} (items : List A) (f : A → Option B) (out : List B)
    (computed : items.mapM f = some out) : List.Forall₂ (fun item value => f item = some value) items out := by
  induction items generalizing out with
  | nil => cases Option.some.inj computed; exact .nil
  | cons item rest ih =>
      cases headAt : f item with
      | none => simp [List.mapM_cons,headAt] at computed
      | some head =>
          cases tailAt : rest.mapM f with
          | none => simp [List.mapM_cons,headAt,tailAt] at computed
          | some tail =>
              have same : head::tail = out := by simpa [List.mapM_cons,headAt,tailAt] using computed
              subst out
              exact .cons headAt (ih tail tailAt)

theorem checkRows_spec (exponent : ℕ) (root : NativeGoldSolinas.Word) (co ev : List Row)
    (checked : checkRows exponent root co ev = true) :
    List.Forall₂ (fun a b => ∃ expected, NativeGoldNtt.forward exponent root a.val = some expected ∧
      expected.map goldCanonical = b.val.map goldCanonical) co ev := by
  induction co generalizing ev with
  | nil => cases ev with
      | nil => exact .nil
      | cons _ _ => contradiction
  | cons a rest ih =>
      cases ev with
      | nil => contradiction
      | cons b tail =>
          cases transformed : NativeGoldNtt.forward exponent root a.val with
          | none => simp only [checkRows,transformed] at checked; contradiction
          | some expected =>
              simp only [checkRows,transformed,Bool.and_eq_true,decide_eq_true_eq] at checked
              exact .cons ⟨expected,transformed,checked.1⟩ (ih tail checked.2)

theorem check_spec (tables : Tables) (shape : Shape) (proof : Proof) (checked : check tables shape proof = true) :
    dimensions shape proof = true ∧ ∃ root, tables.load (log shape.polynomialSize.val) = some root ∧
      List.Forall₂ (fun a b => ∃ expected, NativeGoldNtt.forward (log shape.polynomialSize.val) root a.val = some expected ∧
        expected.map goldCanonical = b.val.map goldCanonical) proof.coefficients.val proof.evaluations.val := by
  unfold check at checked
  split at checked
  · rename_i valid
    cases loaded : tables.load (log shape.polynomialSize.val) with
    | none => simp only [loaded] at checked; contradiction
    | some root => exact ⟨valid,root,rfl,checkRows_spec _ _ _ _ (by simpa only [loaded] using checked)⟩
  · contradiction

theorem rowPoints_spec (shape : Shape) (values : List GoldWord) (points : List (List GoldWord))
    (computed : rowPoints shape values = some points) : values.length = shape.width.val*rowVariables shape ∧
      points = (List.range shape.width.val).map (fun i => (values.drop (i*rowVariables shape)).take (rowVariables shape)) ∧
      points.length = shape.width.val := by
  unfold rowPoints at computed
  split at computed
  · rename_i count
    cases Option.some.inj computed
    exact ⟨count,rfl,by simp⟩
  · contradiction

theorem sourceQuery_spec (shape : Shape) (compression : List Pair) (point : List GoldWord) (query : NativeGoldPcsWire.Query)
    (computed : sourceQuery shape compression point = some query) :
    ∃ tail, List.Forall₂ (fun value pair => rowPair shape.width.val value = some pair) point tail ∧ query.models = compression++tail := by
  obtain ⟨tail,tailAt,packed⟩ := Option.bind_eq_some_iff.mp computed
  exact ⟨tail,mapM_related _ _ _ tailAt,NativeGoldPcsWire.fromPairs_spec _ _ packed⟩

theorem prepare_spec (shape : Shape) (proof : Proof) (points : List (List GoldWord)) (compression : List Pair)
    (out : Obligations) (computed : prepare shape proof points compression = some out) :
    List.Forall₂ (fun point query => sourceQuery shape compression point = some query) points out.queries.val ∧
      List.Forall₂ (fun row value => compressedValue shape compression row = some value) proof.coefficients.val out.coefficients.val ∧
      List.Forall₂ (fun row value => compressedValue shape compression row = some value) proof.evaluations.val out.evaluations.val := by
  obtain ⟨qs,qAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨queries,queriesAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨cs,cAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨coefficients,coAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨es,eAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨evaluations,evAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact ⟨by rw [vector_spec _ _ queriesAt]; exact mapM_related _ _ _ qAt,
    by rw [vector_spec _ _ coAt]; exact mapM_related _ _ _ cAt,
    by rw [vector_spec _ _ evAt]; exact mapM_related _ _ _ eAt⟩

end FormalProof4FHE.HasteBoots.NativeGoldNttRelationData
