module
public import FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation
public import FormalProof4FHE.HasteBoots.NativePackedInterpolation
@[expose] public section

/-! Raw `packed::lagrange_weights`: ascending native node scan, exact unit
vector at a node, then ascending numerator/denominator products and one raw
division per coefficient. This is distinct from message interpolation. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldArithmetic (add sub mul)
open NativeGoldBaseInterpolation (equal divide)
open scoped BigOperators

inductive Scan where
  | hit (index : ℕ)
  | offNodes (nodes : List GoldWord)
  deriving DecidableEq

def scan (point : GoldWord) : ℕ → ℕ → GoldWord → List GoldWord → Scan
  | 0,_,_,nodes => .offNodes nodes
  | remaining+1,index,node,nodes =>
      if equal point node then .hit index
      else scan point remaining (index+1) (add node 1) (nodes++[node])

def products (nodes : List GoldWord) (point : GoldWord) (index : Fin nodes.length) : GoldWord × GoldWord :=
  (List.ofFn (fun other : Fin nodes.length => other)).foldl (fun state other =>
    if other = index then state else
      (mul state.1 (sub point (nodes.get other)),mul state.2 (sub (nodes.get index) (nodes.get other)))) (1,1)

def coefficient (nodes : List GoldWord) (point : GoldWord) (index : Fin nodes.length) : Option GoldWord :=
  let factors := products nodes point index
  divide factors.1 factors.2

def weights (count : ℕ) (point : GoldWord) : Option (List GoldWord) :=
  match scan point count 0 0 [] with
  | .hit index => some (List.ofFn (fun other : Fin count => if other.val = index then 1 else 0))
  | .offNodes nodes => (List.ofFn (fun index : Fin nodes.length => index)).mapM (coefficient nodes point)

noncomputable section

/-- The actual scan fixes the complete raw node vector, or returns the
original node ordinal; no canonicalized replacement vector is constructed. -/
theorem scan_spec (point : GoldWord) (remaining index : ℕ) (node : GoldWord) (nodes : List GoldWord)
    (atNode : goldValue node = (index : Goldilocks))
    (scanned : nodes.map goldValue = (List.range index).map (fun i : ℕ => (i : Goldilocks)))
    (away : ∀ j, j < index → goldValue point ≠ (j : Goldilocks)) :
    match scan point remaining index node nodes with
    | .hit found => index ≤ found ∧ found < index+remaining ∧ goldValue point = (found : Goldilocks)
    | .offNodes result => result.map goldValue = (List.range (index+remaining)).map (fun i : ℕ => (i : Goldilocks)) ∧
        ∀ j, j < index+remaining → goldValue point ≠ (j : Goldilocks) := by
  induction remaining generalizing index node nodes with
  | zero => simpa only [scan,Nat.add_zero] using And.intro scanned away
  | succ remaining ih =>
      by_cases matched : equal point node = true
      · simp only [scan,matched,ite_true]
        refine ⟨le_rfl,by omega,?_⟩
        have same : goldValue point = goldValue node := by
          exact (NativeFieldRepresentation.goldValue_eq_iff point node).mpr (of_decide_eq_true matched)
        exact same.trans atNode
      · rw [scan,ite_eq_right matched]
        have nextNode : goldValue (add node 1) = ((index+1 : ℕ) : Goldilocks) := by
          rw [NativeGoldArithmetic.add_value,atNode,Nat.cast_add,Nat.cast_one]
          rfl
        have nextPrefix : (nodes++[node]).map goldValue =
            (List.range (index+1)).map (fun i : ℕ => (i : Goldilocks)) := by
          simp only [List.map_append,scanned,List.range_succ,List.map_cons,List.map_nil,atNode]
        have nextAway : ∀ j, j < index+1 → goldValue point ≠ (j : Goldilocks) := by
          intro j inside
          by_cases old : j < index
          · exact away j old
          · have same : j = index := by omega
            subst j
            intro equalValues
            apply matched
            exact decide_eq_true ((NativeFieldRepresentation.goldValue_eq_iff point node).mp
              (equalValues.trans atNode.symm))
        have later := ih (index+1) (add node 1) (nodes++[node]) nextNode nextPrefix nextAway
        cases actual : scan point remaining (index+1) (add node 1) (nodes++[node]) with
        | hit found => rw [actual] at later; exact ⟨by omega,by omega,later.2.2⟩
        | offNodes result => simpa only [actual,Nat.add_assoc,Nat.add_comm 1 remaining] using later

private theorem fold_products {n : ℕ} (nodes : Fin n → GoldWord) (point : GoldWord) (index : Fin n)
    (items : List (Fin n)) (state : GoldWord × GoldWord) :
    let result := items.foldl (fun state other => if other = index then state else
      (mul state.1 (sub point (nodes other)),mul state.2 (sub (nodes index) (nodes other)))) state
    goldValue result.1 = goldValue state.1 * (items.map (fun other =>
      if other = index then 1 else goldValue point-goldValue (nodes other))).prod ∧
    goldValue result.2 = goldValue state.2 * (items.map (fun other =>
      if other = index then 1 else goldValue (nodes index)-goldValue (nodes other))).prod := by
  induction items generalizing state with
  | nil => simp only [List.foldl_nil,List.map_nil,List.prod_nil,mul_one,and_self]
  | cons other rest ih =>
      by_cases same : other = index <;>
        simpa only [List.foldl_cons,same,ite_true,ite_false,List.map_cons,List.prod_cons,
          NativeGoldArithmetic.mul_value,NativeGoldArithmetic.sub_value,one_mul,mul_assoc] using
          ih (if other = index then state else
            (mul state.1 (sub point (nodes other)),mul state.2 (sub (nodes index) (nodes other))))

theorem products_value (nodes : List GoldWord) (point : GoldWord) (index : Fin nodes.length) :
    goldValue (products nodes point index).1 =
      (∏ other, if other = index then 1 else goldValue point-goldValue (nodes.get other)) ∧
    goldValue (products nodes point index).2 =
      (∏ other, if other = index then 1 else goldValue (nodes.get index)-goldValue (nodes.get other)) := by
  have actual := fold_products nodes.get point index (List.ofFn (fun other => other)) (1,1)
  simpa only [products,List.map_ofFn,Fin.prod_ofFn,Function.comp_def,show goldValue 1 = 1 from rfl,one_mul] using actual

private theorem prod_skip {n : ℕ} (index : Fin n) (f : Fin n → Goldilocks) :
    (∏ other, if other = index then 1 else f other) = ∏ other ∈ Finset.univ.erase index, f other := by
  classical
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ index)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro other member
  exact ite_eq_right (Finset.mem_erase.mp member).1

/-- All native denominators are nonzero once the scanned nodes are distinct. -/
theorem denominator_nonzero (nodes : List GoldWord) (distinct : Function.Injective (fun i : Fin nodes.length => goldValue (nodes.get i)))
    (point : GoldWord) (index : Fin nodes.length) : goldValue (products nodes point index).2 ≠ 0 := by
  rw [(products_value nodes point index).2]
  apply Finset.prod_ne_zero_iff.mpr
  intro other _
  split
  · exact one_ne_zero
  · rename_i different
    exact sub_ne_zero.mpr (fun same => different (distinct same).symm)

/-- One literal native product/quotient coefficient equals the Lagrange
basis coefficient of those same scanned nodes, at every point. -/
theorem coefficient_value (nodes : List GoldWord)
    (distinct : Function.Injective (fun i : Fin nodes.length => goldValue (nodes.get i)))
    (point : GoldWord) (index : Fin nodes.length) :
    (coefficient nodes point index).map goldValue = some
      ((Lagrange.basis Finset.univ (fun i => goldValue (nodes.get i)) index).eval (goldValue point)) := by
  rw [coefficient,NativeGoldBaseInterpolation.divide_value]
  simp only [NativeInterpolationField.arithmetic,denominator_nonzero nodes distinct point index,ite_false]
  rw [(products_value nodes point index).1,(products_value nodes point index).2,
    prod_skip,prod_skip]
  exact congrArg some (NativePackedInterpolation.basis_eval
    (⟨(fun i => goldValue (nodes.get i)),distinct⟩ : Fin nodes.length ↪ Goldilocks) (goldValue point) index).symm

theorem mapM_project {A B C : Type} (items : List A) (f : A → Option B) (project : B → C) (g : A → C)
    (meaning : ∀ item ∈ items, (f item).map project = some (g item)) :
    (items.mapM f).map (List.map project) = some (items.map g) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨value,read,valueEq⟩ := Option.map_eq_some_iff.mp (meaning item List.mem_cons_self)
      have tailMeaning := ih (fun entry member => meaning entry (List.mem_cons_of_mem item member))
      obtain ⟨values,readValues,valuesEq⟩ := Option.map_eq_some_iff.mp tailMeaning
      simp [List.mapM_cons,read,readValues,valueEq,valuesEq]

/-- The complete raw algorithm, including its early node return, produces
the consecutive-node Lagrange weights at the original challenge. No node,
denominator, successful-division or coefficient-meaning certificate is input. -/
theorem weights_value (count : ℕ) (small : count ≤ goldilocksModulus) (point : GoldWord) :
    (weights count point).map (List.map goldValue) = some (List.ofFn (fun index : Fin count =>
      (Lagrange.basis Finset.univ (NativePackedInterpolation.consecutive goldilocksModulus small) index).eval (goldValue point))) := by
  have actual := scan_spec point count 0 0 [] rfl rfl (by intro j inside; omega)
  cases result : scan point count 0 0 [] with
  | hit found =>
      rw [result] at actual
      simp only [Nat.zero_add] at actual
      rw [weights,result,Option.map_some,List.map_ofFn]
      apply congrArg some
      apply congrArg List.ofFn
      funext index
      let hit : Fin count := ⟨found,actual.2.1⟩
      have pointEq : goldValue point = NativePackedInterpolation.consecutive goldilocksModulus small hit := actual.2.2
      rw [pointEq]
      change goldValue (if index.val = found then 1 else 0) = _
      by_cases same : index = hit
      · subst index
        rw [ite_eq_left (show hit.val = found from rfl)]
        change (1 : Goldilocks) = _
        exact (Lagrange.eval_basis_self
          (NativePackedInterpolation.consecutive (F := Goldilocks) goldilocksModulus small).injective.injOn (Finset.mem_univ hit)).symm
      · have different : index.val ≠ found := fun equal => same (Fin.ext equal)
        rw [ite_eq_right different]
        change (0 : Goldilocks) = _
        exact (Lagrange.eval_basis_of_ne same (Finset.mem_univ hit)).symm
  | offNodes nodes =>
      rw [result] at actual
      simp only [Nat.zero_add] at actual
      rw [weights,result]
      have countEq : nodes.length = count := by
        have lengths := congrArg List.length actual.1
        simpa only [List.length_map,List.length_range] using lengths
      subst count
      have nodeField (index : Fin nodes.length) : goldValue (nodes.get index) = (index.val : Goldilocks) := by
        have found := congrArg (fun values : List Goldilocks => values[index.val]?.getD 0) actual.1
        simpa only [List.getElem?_map,List.getElem?_eq_getElem index.isLt,
          List.getElem?_eq_getElem (by simpa only [List.length_range] using index.isLt : index.val < (List.range nodes.length).length),
          List.getElem_range,Option.map_some,Option.getD_some,List.get_eq_getElem] using found
      have distinct : Function.Injective (fun i : Fin nodes.length => goldValue (nodes.get i)) := by
        intro first second equal
        apply (NativePackedInterpolation.consecutive (F := Goldilocks) goldilocksModulus small).injective
        change (first.val : Goldilocks) = (second.val : Goldilocks)
        rw [←nodeField first,←nodeField second]
        exact equal
      have interpreted := mapM_project (List.ofFn (fun index : Fin nodes.length => index)) (coefficient nodes point) goldValue
        (fun index => (Lagrange.basis Finset.univ (fun i => goldValue (nodes.get i)) index).eval (goldValue point))
        (fun index _ => coefficient_value nodes distinct point index)
      have sameNodes : (fun i : Fin nodes.length => goldValue (nodes.get i)) = fun i => (i.val : Goldilocks) := funext nodeField
      rw [sameNodes] at interpreted
      simp only [List.map_ofFn,Function.comp_def] at interpreted
      exact interpreted

theorem weights_complete (count : ℕ) (small : count ≤ goldilocksModulus) (point : GoldWord) :
    ∃ result, weights count point = some result ∧ result.map goldValue = List.ofFn (fun index : Fin count =>
      (Lagrange.basis Finset.univ (NativePackedInterpolation.consecutive goldilocksModulus small) index).eval (goldValue point)) :=
  Option.map_eq_some_iff.mp (weights_value count small point)

theorem weights_length (count : ℕ) (small : count ≤ goldilocksModulus) (point : GoldWord) (result : List GoldWord)
    (computed : weights count point = some result) : result.length = count := by
  have actual := weights_value count small point
  rw [computed,Option.map_some,Option.some.injEq] at actual
  have lengths := congrArg List.length actual
  simpa only [List.length_map,List.length_ofFn] using lengths

end
end FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights
