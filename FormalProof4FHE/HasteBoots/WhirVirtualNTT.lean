module
public import FormalProof4FHE.HasteBoots.WhirGoldFour
public import FormalProof4FHE.HasteBoots.NativeGoldNttMeaning
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldCacheRCU

@[expose] public section
/-! Virtual NTT weights for deferred LiftWHIR. The block order comes from the
scalar Goldilocks transform. The inverse here is a field transform. Refinement
of the in-place inverse kernel and its parallel scheduling remains separate. -/
namespace FormalProof4FHE.HasteBoots.WhirVirtualNTT
open NativeFields NativeFieldRepresentation WhirGoldFour
open ConcreteNTTGoldTable (Table newTable)
open ConcreteNTTGoldCacheRCU (Machine Reachable)
noncomputable section

abbrev embed := algebraMap Goldilocks K
abbrev Slot (l : ℕ) := Fin (2^l)
def node (l : ℕ) (t : Table) (i : Slot l) :=
  embed (NTTButterfly.nodes l (t.root.val : Goldilocks) i)

variable {l : ℕ} {t : Table} (built : newTable l = .created t)
include built in
theorem node_power (i : Slot l) : node l t i ^ (2^l) = -1 := by
  rw [node,← map_pow,NTTButterfly.nodes_power _ _ (ConcreteNTTGoldTable.root_primitive _ _ built),
    map_neg,map_one]

include built in
theorem node_ne (i : Slot l) : node l t i ≠ 0 := by
  intro h
  have bad := node_power built i
  rw [h,zero_pow (by positivity)] at bad
  exact neg_ne_zero.mpr one_ne_zero bad.symm

include built in
theorem distinct : Function.Injective (node l t) :=
  (algebraMap Goldilocks K).injective.comp
    (NTTButterfly.nodes_injective _ _ (ConcreteNTTGoldTable.root_primitive _ _ built))

theorem size_ne (l : ℕ) : ((2^l : ℕ) : K) ≠ 0 := by
  have two : (2 : Goldilocks) ≠ 0 := by decide
  have h := map_ne_zero_of_mem_nonZeroDivisors (algebraMap Goldilocks K)
    (algebraMap Goldilocks K).injective (mem_nonZeroDivisors_of_ne_zero two)
  rw [map_ofNat] at h
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact pow_ne_zero _ h

def forward (t : Table) (x : Slot l → K) (i : Slot l) :=
  ∑ j : Slot l, x j * node l t i ^ j.val

def inverse (t : Table) (w : Slot l → K) (j : Slot l) :=
  (∑ i : Slot l, w i / node l t i ^ j.val) / ((2^l : ℕ) : K)

def transpose (t : Table) (w : Slot l → K) (j : Slot l) :=
  ∑ i : Slot l, w i * node l t i ^ j.val

include built in
theorem orthogonal (i k : Slot l) :
    (∑ j : Slot l, (node l t i / node l t k) ^ j.val) =
      if k = i then ((2^l : ℕ) : K) else 0 := by
  by_cases eq : k = i
  · subst k
    simp [div_self (node_ne built i),Slot]
  have diff : node l t i / node l t k ≠ 1 := by
    intro h
    exact eq (distinct built ((div_eq_one_iff_eq (node_ne built k)).mp h)).symm
  rw [ite_eq_right eq,Fin.sum_univ_eq_sum_range (fun j => (node l t i / node l t k) ^ j),
    geom_sum_eq diff,div_pow,node_power built,node_power built]
  simp

include built in
theorem forward_inverse (w : Slot l → K) : forward t (inverse t w) = w := by
  funext i
  simp only [forward,inverse,Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : Slot l, (w k / ((2^l : ℕ) : K)) *
        ∑ j : Slot l, (node l t i / node l t k) ^ j.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_pow]
      ring
    _ = w i := by
      simp [orthogonal built,mul_ite]
      exact div_mul_cancel₀ _ (by simpa using size_ne l)

include built in
theorem inverse_forward (x : Slot l → K) : inverse t (forward t x) = x := by
  have surj : Function.Surjective (forward (l := l) t) :=
    fun w => ⟨inverse t w,forward_inverse built w⟩
  exact (Finite.injective_iff_surjective.mpr surj) (forward_inverse built _)
/-- Scale the first entry by N and the reversed tail by -N. -/
def reflect (x : Slot l → K) (j : Slot l) : K :=
  if h : j.val = 0 then x j * ((2^l : ℕ) : K)
  else x ⟨2^l - j.val, Nat.sub_lt (by positivity) (Nat.pos_of_ne_zero h)⟩ *
    -((2^l : ℕ) : K)

include built in
theorem reflected (w : Slot l → K) : reflect (inverse t w) = transpose t w := by
  funext j
  unfold reflect
  split
  next h =>
    rw [inverse,div_mul_cancel₀ _ (size_ne l)]
    simp [transpose,h]
  next h =>
    rw [inverse,mul_neg,div_mul_cancel₀ _ (size_ne l),← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change -(w i / node l t i ^ (2^l - j.val)) = w i * node l t i ^ j.val
    rw [← neg_div,div_eq_iff (pow_ne_zero _ (node_ne built i)),mul_assoc,
      ← pow_add,Nat.add_sub_of_le j.isLt.le,node_power built,mul_neg_one]

theorem adjoint (t : Table) (x w : Slot l → K) :
    (∑ i, forward t x i * w i) = ∑ j, x j * transpose t w j := by
  simp only [forward,transpose,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def rootWord (t : Table) (h : newTable l = .created t) : NativeGoldSolinas.Word :=
  ⟨t.root.val, ConcreteNTTGoldTable.root_canonical _ _ h⟩

def input (l : ℕ) (xs : List GoldWord) (i : Slot l) :=
  embed (goldValue (xs[i.val]?.getD 0))

include built in
theorem native_forward (xs : List GoldWord) (size : xs.length = 2^l) :
    (NativeGoldNtt.forwardData l (rootWord t built) xs).map (embed ∘ goldValue) =
      List.ofFn (forward t (input l xs)) := by
  rw [← List.map_map (g := embed) (f := goldValue),
    NativeGoldNttMeaning.forwardData_evaluation l (rootWord t built) xs size
      (ConcreteNTTGoldTable.root_primitive _ _ built),List.map_ofFn]
  congr 1
  funext i
  change embed (∑ j : Slot l, goldValue (xs[j.val]?.getD 0) *
    NTTButterfly.nodes l (t.root.val : Goldilocks) i ^ j.val) = _
  simp only [forward,input,node,map_sum,map_mul,map_pow]

/-- Base-field inverse for one coordinate of an extension block. -/
def baseInverse (t : Table) (w : Slot l → Goldilocks) (j : Slot l) :=
  (∑ i : Slot l, w i / NTTButterfly.nodes l (t.root.val : Goldilocks) i ^ j.val) /
    ((2^l : ℕ) : Goldilocks)

def lane (t : Table) (w : Slot l → Goldilocks) (j : Slot l) : Goldilocks :=
  if h : j.val = 0 then baseInverse t w j * ((2^l : ℕ) : Goldilocks)
  else baseInverse t w ⟨2^l - j.val,Nat.sub_lt (by positivity) (Nat.pos_of_ne_zero h)⟩ *
    -((2^l : ℕ) : Goldilocks)

def coords (t : Table) (w : Slot l → K) (j : Slot l) :=
  ∑ d, lane t (fun i => WhirGoldFour.basis.repr (w i) d) j • WhirGoldFour.basis d

include built in
theorem lane_eq (w : Slot l → Goldilocks) (j : Slot l) :
    embed (lane t w j) = transpose t (embed ∘ w) j := by
  rw [← reflected built]
  unfold reflect lane
  split <;> simp only [baseInverse,inverse,node,map_mul,map_div₀,map_sum,map_pow,
    map_neg,map_natCast,Function.comp_apply]

include built in
theorem coords_eq (w : Slot l → K) : coords t w = transpose t w := by
  funext j
  unfold coords
  simp only [Algebra.smul_def,lane_eq built,transpose,Function.comp_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← WhirGoldFour.basis.sum_repr (w i)]
  simp only [Finset.sum_mul,Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro d _
  ring

def block (l : ℕ) (w : ℕ → K) (b : ℕ) (j : Slot l) :=
  w (2^l * b + j.val)

def atLog (log : ℕ) (table : Table) (w : ℕ → K) (a : ℕ) :=
  coords table (block log w (a / 2^log)) ⟨a % 2^log,Nat.mod_lt _ (by positivity)⟩

/-- Total staging function for the reader. Zero extends invalid parameters
outside the successful transform domain. No rejection behavior is inferred. -/
def weights (tag : Option ℕ) (w : ℕ → K) (a : ℕ) : K :=
  match tag with
  | none => w a
  | some n =>
    let log := n.log2
    if n = 2^log then
      match newTable log with
      | .created table => atLog log table w a
      | _ => 0
    else 0

theorem direct : weights none = id := rfl

include built in
theorem at_block (w : ℕ → K) (b : ℕ) :
    block l (weights (some (2^l)) w) b = transpose t (block l w b) := by
  funext j
  have pos : 0 < 2^l := by positivity
  change weights _ _ _ = _
  rw [weights]
  rw [Nat.log2_two_pow,ite_eq_left rfl,built]
  simp only [atLog,Nat.mul_add_div pos,
    Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,
    coords_eq built]

theorem cached (m : Machine) (reachable : Reachable m)
    (found : ConcreteNTTCacheLookup.lookup m.current.tables l = some t) (w : ℕ → K) (b : ℕ) :
    block l (weights (some (2^l)) w) b = transpose t (block l w b) :=
  at_block (ConcreteNTTGoldCacheRCU.retained_table_origin m reachable l t found) w b

include built in
theorem native_dot (xs : List GoldWord) (size : xs.length = 2^l) (w : ℕ → K) (b : ℕ) :
    let ys := NativeGoldNtt.forwardData l (rootWord t built) xs
    (∑ i : Slot l, embed (goldValue (ys[i.val]?.getD 0)) * block l w b i) =
      ∑ j : Slot l, input l xs j * block l (weights (some (2^l)) w) b j := by
  intro ys
  rw [at_block built,← adjoint]
  apply Finset.sum_congr rfl
  intro i _
  have h := native_forward built xs size
  have len := congrArg List.length h
  rw [List.length_map,List.length_ofFn] at len
  have hi : i.val < ys.length := i.isLt.trans_eq len.symm
  have e := congrArg (fun z => z[i.val]?) h
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem
    (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn,Option.map_some] at e
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  exact congrArg (fun a => a * block l w b i) (Option.some.inj e)

/-- Stage metadata includes the original polynomial sizes and the
GKR query position. A direct GKR tag suffices for the reader. -/
structure Plan (n : ℕ) where
  tags : List (Option ℕ)
  count : tags.length = n
  gkr : Fin tags.length
  tag : tags.get gkr = none

namespace Plan
variable {n m : ℕ} (p : Plan n)

def cast (h : n = m) : Plan m := ⟨p.tags,p.count.trans h,p.gkr,p.tag⟩
def selected := p.gkr.cast p.count
def kind (i : Fin n) := p.tags.get (i.cast p.count.symm)
def apply (i : Fin n) := weights (p.kind i)

theorem plain : p.apply p.selected = id := by
  change weights (p.tags.get p.gkr) = id
  rw [p.tag,direct]

theorem transform (i : Fin n) (tag : p.kind i = some (2^l))
    (mch : Machine) (reachable : Reachable mch)
    (found : ConcreteNTTCacheLookup.lookup mch.current.tables l = some t) (w : ℕ → K) (b : ℕ) :
    block l (p.apply i w) b = transpose t (block l w b) := by
  rw [apply,tag,cached mch reachable found]

end Plan
end
end FormalProof4FHE.HasteBoots.WhirVirtualNTT
