module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries
@[expose] public section

/-! Native public endpoint folding and ordered accumulator checks. Endpoint
halves are folded from their actual raw buffers. Matrix products and add_mul
accumulators keep native order. Checked reads and per-lane short circuiting
are retained, including the ordered sum of every carry/wrap branch. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks
open NativeGoldAccumulatorWire (Shape coefficientVariables rowVariables)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldMatrix (Matrix)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Row Table)
open NativeFieldRepresentation (GoldWord goldCanonical goldValue)

def coefficientValues (shape : Shape) (width : Usize) (base : List Pair) (endpoint : Row) : Option (List (List GoldWord)) :=
  (coefficientVariables shape width).bind (fun c =>
    (List.range (endpoint.val.length/shape.polynomialSize.val)).mapM (fun half =>
      NativeGoldPackedFold.evaluate ⟨c,width.val,(endpoint.val.drop (half*shape.polynomialSize.val)).take shape.polynomialSize.val⟩ (base.take c)))
def mixHalves (base : List Pair) (halves : List (List GoldWord)) (weight : Matrix) : Option (List GoldWord) :=
  (halves[0]?).bind (fun left =>
    (NativeGoldMatrixAccumulate.apply weight.width weight left (List.replicate weight.width 0)).bind (fun a =>
      (halves[1]?).bind (fun right =>
        (NativeGoldMatrixAccumulate.apply weight.width weight right (List.replicate weight.width 0)).bind (fun b =>
          base.getLast?.bind (fun half =>
            (NativeGoldMatrixAccumulate.apply weight.width half.zero a (List.replicate weight.width 0)).bind (fun result =>
              NativeGoldMatrixAccumulate.apply weight.width half.one b result))))))
def weightLoop (c row : ℕ) (base : List Pair) : ℕ → ℕ → Matrix → Option Matrix
  | 0,_,weight => some weight
  | count+1,position,weight => (base[c+position]?).bind (fun pair =>
      (NativeGoldMatrixProduct.mul (if (row/2^position)%2 = 0 then pair.zero else pair.one) weight).bind
        (weightLoop c row base count (position+1)))
def rowWeight (shape : Shape) (width : Usize) (base : List Pair) (row : ℕ) : Option Matrix :=
  (coefficientVariables shape width).bind (fun c =>
    (NativeGoldAccumulatorQueries.identity width.val).bind (weightLoop c row base (rowVariables shape) 0))
structure Expected where
  width : Usize
  initial : List GoldWord
  final : List GoldWord
  correctionInitial : List GoldWord
  correctionFinal : List GoldWord
def prepare (shape : Shape) (initial final : Row) (base : List Pair) (values : Vector Table) : Option Expected :=
  (values.val[0]?).bind (fun input => (input.val[0]?).bind (fun row =>
    let width : Usize := ⟨row.val.length,row.property⟩
    (coefficientValues shape width base initial).bind (fun init =>
      (coefficientValues shape width base final).bind (fun last =>
        (NativeGoldAccumulatorQueries.identity width.val).bind (fun unit =>
          (mixHalves base init unit).bind (fun expectedInitial =>
            (mixHalves base last unit).bind (fun expectedFinal =>
              (rowWeight shape width base (shape.paddedRounds.val-1)).bind (fun wrapWeight =>
                (mixHalves base init wrapWeight).bind (fun correctionInitial =>
                  (rowWeight shape width base (shape.rounds.val-1)).bind (fun endWeight =>
                    (mixHalves base last endWeight).map (fun correctionFinal =>
                      ⟨width,expectedInitial,expectedFinal,correctionInitial,correctionFinal⟩)))))))))))
def entry (values : Vector Table) (source query lane : ℕ) : Option GoldWord :=
  (values.val[source]?).bind (fun table => (table.val[query]?).bind (fun row => row.val[lane]?))
def binary (op : GoldWord → GoldWord → GoldWord) (left right : Option GoldWord) : Option GoldWord :=
  left.bind (fun left => right.map (op left))
def shifted : List Row → ℕ → GoldWord → Option GoldWord
  | [],_,out => some out
  | row::rest,lane,out => (row.val[lane]?).bind (fun value => shifted rest lane (NativeGoldArithmetic.add out value))
def shiftedValue (values : Vector Table) (lane : ℕ) : Option GoldWord :=
  (values.val[0]?).bind (fun input => shifted (input.val.drop 2) lane 0)
def eqThen (left right : Option GoldWord) (next : Unit → Option Bool) : Option Bool :=
  left.bind (fun left => right.bind (fun right => if goldCanonical left = goldCanonical right then next () else some false))
def lane (expected : Expected) (values : Vector Table) (i : ℕ) : Option Bool :=
  eqThen (entry values 2 0 i) (binary NativeGoldArithmetic.sub (entry values 1 0 i) (entry values 0 0 i)) (fun _ =>
    eqThen (entry values 3 0 i) (binary NativeGoldArithmetic.add (entry values 0 0 i) (entry values 4 0 i)) (fun _ =>
      eqThen (entry values 2 1 i) (entry values 5 0 i) (fun _ =>
        eqThen (entry values 2 2 i) (entry values 6 0 i) (fun _ =>
          eqThen (entry values 0 1 i) (expected.initial[i]?) (fun _ =>
            eqThen (entry values 3 1 i) (expected.final[i]?) (fun _ =>
              eqThen (binary NativeGoldArithmetic.sub (shiftedValue values i) (entry values 3 0 i))
                (binary NativeGoldArithmetic.sub (expected.correctionInitial[i]?) (expected.correctionFinal[i]?)) (fun _ => some true)))))))
def lanes (expected : Expected) (values : Vector Table) : ℕ → ℕ → Option Bool
  | 0,_ => some true
  | count+1,position => (lane expected values position).bind (fun checked =>
      if checked then lanes expected values count (position+1) else some false)
def check (expected : Expected) (values : Vector Table) : Option Bool := lanes expected values expected.width.val 0

theorem prepare_width (shape : Shape) (initial final : Row) (base : List Pair) (values : Vector Table) (expected : Expected) (width : ℕ)
    (widths : ∀ table ∈ values.val, ∀ row ∈ table.val, row.val.length = width)
    (computed : prepare shape initial final base values = some expected) : expected.width.val = width := by
  obtain ⟨input,inputAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨row,rowAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  obtain ⟨init,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨unit,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨expectedInitial,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨expectedFinal,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨wrapWeight,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨correctionInitial,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨endWeight,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨correctionFinal,_,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact widths input (List.mem_of_getElem? inputAt) row (List.mem_of_getElem? rowAt)

def Related (left right : Option GoldWord) : Prop :=
  ∃ a b, left = some a ∧ right = some b ∧ goldValue a = goldValue b
theorem eqThen_true (left right : Option GoldWord) (next : Unit → Option Bool) (computed : eqThen left right next = some true) :
    Related left right ∧ next () = some true := by
  obtain ⟨a,leftAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨b,rightAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i equal
    exact ⟨⟨a,b,leftAt,rightAt,(NativeFieldRepresentation.goldValue_eq_iff _ _).mpr equal⟩,rest⟩
  · cases rest
structure LaneFacts (expected : Expected) (values : Vector Table) (i : ℕ) : Prop where
  external : Related (entry values 2 0 i) (binary NativeGoldArithmetic.sub (entry values 1 0 i) (entry values 0 0 i))
  output : Related (entry values 3 0 i) (binary NativeGoldArithmetic.add (entry values 0 0 i) (entry values 4 0 i))
  inputA : Related (entry values 2 1 i) (entry values 5 0 i)
  inputB : Related (entry values 2 2 i) (entry values 6 0 i)
  initial : Related (entry values 0 1 i) (expected.initial[i]?)
  final : Related (entry values 3 1 i) (expected.final[i]?)
  continuity : Related (binary NativeGoldArithmetic.sub (shiftedValue values i) (entry values 3 0 i))
    (binary NativeGoldArithmetic.sub (expected.correctionInitial[i]?) (expected.correctionFinal[i]?))
theorem lane_spec (expected : Expected) (values : Vector Table) (i : ℕ) (computed : lane expected values i = some true) :
    LaneFacts expected values i := by
  obtain ⟨external,next⟩ := eqThen_true _ _ _ computed
  obtain ⟨output,next⟩ := eqThen_true _ _ _ next
  obtain ⟨a,next⟩ := eqThen_true _ _ _ next
  obtain ⟨b,next⟩ := eqThen_true _ _ _ next
  obtain ⟨initial,next⟩ := eqThen_true _ _ _ next
  obtain ⟨final,next⟩ := eqThen_true _ _ _ next
  obtain ⟨continuity,_⟩ := eqThen_true _ _ _ next
  exact ⟨external,output,a,b,initial,final,continuity⟩
theorem lanes_spec (expected : Expected) (values : Vector Table) (count position : ℕ)
    (computed : lanes expected values count position = some true) :
    ∀ i, position ≤ i → i < position+count → LaneFacts expected values i := by
  induction count generalizing position with
  | zero => intro i low high; omega
  | succ count ih =>
      obtain ⟨checked,checkedAt,rest⟩ := Option.bind_eq_some_iff.mp computed
      cases checked with
      | false => cases rest
      | true =>
          intro i low high
          by_cases first : i = position
          · subst i; exact lane_spec _ _ _ checkedAt
          · exact ih _ rest i (by omega) (by omega)
theorem check_spec (expected : Expected) (values : Vector Table) (computed : check expected values = some true) :
    ∀ i < expected.width.val, LaneFacts expected values i := by
  intro i bound
  exact lanes_spec expected values expected.width.val 0 computed i (Nat.zero_le _) (by simpa only [Nat.zero_add] using bound)

end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks
