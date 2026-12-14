module
public import FormalProof4FHE.HasteBoots.WhirVirtualNTT

@[expose] public section
/-! Scalar inverse on functional buffers. The inverse reads the stored
plan entries and normalization constant from the Goldilocks constructor. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttInverse
open NativeFields NativeFieldRepresentation
open NativeGoldSolinas (Word value add_value sub_value mul_value)
open NativeGoldNtt (reverse reverse_bound twiddles stage breadth depthFirst)
open NativeGoldNttTwiddles (reverse_involution twiddles_value)
open NativeGoldNttMeaning (view)

open ConcreteNTTGoldTable (Table newTable plan_certified root_primitive)
open ConcreteNTTTwiddleIndices (opposite opposite_lt opposite_involutive)
open WhirVirtualNTT (Slot rootWord baseInverse embed)
open WhirGoldFour (K)

theorem bit_reverse (l i j : ℕ) (hj : j < l) :
    (reverse l i).testBit j = i.testBit (l-1-j) := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    rw [reverse]
    have bound := reverse_bound l (i/2)
    by_cases h : j < l
    · have low := Nat.testBit_mod_two_pow (i%2*2^l+reverse l (i/2)) l j
      rw [Nat.mul_comm (i%2),Nat.mul_add_mod,Nat.mod_eq_of_lt bound,
        ih _ h,Nat.testBit_div_two,show l-1-j+1 = l+1-1-j by omega] at low
      simpa only [h,decide_true,Bool.true_and,Nat.mul_comm (2^l)] using low.symm
    · have eq : j = l := by omega
      subst j
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.mul_comm (i%2),Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt bound,add_zero,Nat.mod_mod,show l+1-1-l = 0 by omega,Nat.testBit_zero]

theorem word_reverse (l i : ℕ) (width : l ≤ 64) :
    ConcreteNTTBitReverse.word l i = reverse l i := by
  rw [ConcreteNTTBitReverse.word_eq_narrow _ _ width]
  apply Nat.eq_of_testBit_eq
  intro j
  change (BitVec.ofNat l i).reverse.getLsbD j = _
  rw [BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD,BitVec.getLsbD_ofNat]
  by_cases h : j < l
  · simp only [h,show l-1-j < l by omega,decide_true,Bool.true_and,bit_reverse l i j h]
  · rw [Nat.testBit_eq_false_of_lt ((reverse_bound l i).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))]
    simp [h]

def word (x : Goldilocks) : Word := ⟨x.val,x.val_lt⟩

theorem value_word (x : Goldilocks) : value (word x) = x := ZMod.natCast_zmod_val x

def stored (t : Table) : List Word :=
  t.plan.inverseTwiddle.toList.map (fun x => word (x.val : Goldilocks))

variable {n : ℕ} {t : Table} (built : newTable n = .created t)

include built in
theorem width_bound : n ≤ 64 := by
  obtain ⟨s,hs,_⟩ := ConcreteNTTGoldPlan.origin _ _ (ConcreteNTTGoldTable.origin _ _ built).1
  have h := ConcreteNTTConstructedTwiddles.goldilocks_prefix_domain _ _
    (ConcreteNTTConstructedTwiddles.goldilocks_origin _ _ hs)
  omega

include built in
theorem reciprocal (i : ℕ) (hi : i < 2^n) :
    view (twiddles n (rootWord t built)) i * view (stored t) i = 1 := by
  let j := reverse n i
  let k := opposite (2^n) j
  have hj : j < 2^n := reverse_bound _ _
  have hk : k < 2^n := opposite_lt _ _ (by positivity)
  have cert := plan_certified _ _ built
  have read := (cert.twiddleValues k hk).2
  have addr : ConcreteNTTTwiddleIndices.inverse n k = i := by
    rw [ConcreteNTTTwiddleIndices.inverse,word_reverse _ _ (width_bound built),
      opposite_involutive _ _ hj,reverse_involution _ _ hi]
  rw [addr] at read
  have hm : t.plan.divisor.divisor.val = goldilocksModulus := by
    rw [cert.retainedDivisor,cert.modulus]; rfl
  have cast := ConcreteNTTTwiddleArray.inverseWord_cast _ cert.initialized t.plan.root k
  rw [hm,← (ConcreteNTTGoldTable.origin _ _ built).2] at cast
  simp only [view,stored,List.getElem?_map,Array.getElem?_toList,read,Option.map_some,
    Option.getD_some,value_word,List.getElem?_eq_getElem (show i < (twiddles n (rootWord t built)).length by
      rw [NativeGoldNtt.twiddles_length]; exact hi),twiddles_value _ _ ⟨i,hi⟩]
  rw [← (ConcreteNTTGoldTable.origin _ _ built).2,cast]
  change (t.root.val : Goldilocks)^j * (if k = 0 then 1 else -(t.root.val : Goldilocks)^k) = 1
  by_cases e : j = 0
  · simp [k,e,opposite]
  · have h : k = 2^n-j := Nat.mod_eq_of_lt (by omega)
    rw [h,ite_eq_right (show 2^n-j ≠ 0 by omega),mul_neg,← pow_add,Nat.add_sub_of_le hj.le,
      NTTButterfly.half_power (root_primitive _ _ built),neg_neg]
def invEntry (r start : ℕ) (tw data : List Word) (i : ℕ) : Word :=
  let t := 2^r
  let g := i/(2*t)
  let a := g*(2*t)+i%t
  let x := data[a]?.getD 0
  let y := data[a+t]?.getD 0
  if i/t%2 = 0 then NativeGoldSolinas.add x y
  else NativeGoldSolinas.mul (NativeGoldSolinas.sub x y) (tw[start+g]?.getD 0)

def invStage (l r start : ℕ) (tw data : List Word) :=
  (List.range (2^l)).map (invEntry r start tw data)

theorem inv_len (l r start : ℕ) (tw data : List Word) :
    (invStage l r start tw data).length = 2^l := by simp [invStage]

theorem butterfly (l r start g j : ℕ) (tw data : List Word) (hj : j < 2^r)
    (ha : g*(2*2^r)+j+2^r < 2^l) :
    let a := g*(2*2^r)+j
    let out := stage l r start tw data
    let z := view data (a+2^r) * view tw (start+g)
    view out a = view data a + z ∧ view out (a+2^r) = view data a - z := by
  let t := 2^r
  let a := g*(2*t)+j
  have ht : 0 < t := by dsimp [t]; positivity
  change j < t at hj
  change a+t < 2^l at ha
  have lo : a/(2*t) = g := by
    unfold a
    rw [Nat.mul_comm g,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
  have hi : (a+t)/(2*t) = g := by
    unfold a
    rw [Nat.add_assoc,Nat.mul_comm g,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
  have low : a = t*(2*g)+j := by unfold a; ring
  have high : a+t = t*(2*g+1)+j := by unfold a; ring
  have lm : a%t = j := by rw [low,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have hm : (a+t)%t = j := by rw [high,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have lp : a/t%2 = 0 := by rw [low,Nat.mul_add_div ht,Nat.div_eq_of_lt hj]; omega
  have hp : (a+t)/t%2 ≠ 0 := by rw [high,Nat.mul_add_div ht,Nat.div_eq_of_lt hj]; omega
  have read (i : ℕ) (h : i < 2^l) :
      view (stage l r start tw data) i = value (NativeGoldNttStages.entry r start tw data i) := by
    rw [view,List.getElem?_eq_getElem (by rw [NativeGoldNtt.stage_length]; exact h),
      Option.getD_some,NativeGoldNttStages.stage_get _ _ _ _ _ ⟨i,h⟩]
  dsimp only
  rw [read a (by omega),read (a+t) ha]
  dsimp only [t] at lo hi lm hm lp hp ⊢
  simp only [NativeGoldNttStages.entry,lo,hi,lm,hm,lp,ite_eq_right hp,ite_true,add_value,
    sub_value,mul_value,view]
  exact ⟨trivial,trivial⟩

def Scaled (l : ℕ) (c : Goldilocks) (out src : List Word) : Prop :=
  out.length = 2^l ∧ ∀ i < 2^l, view out i = c * view src i

theorem cancel_stage (l r start : ℕ) (tw itw data buf : List Word) (c : Goldilocks)
    (hr : r < l)
    (recip : ∀ i < 2^l, view tw (start+i/(2*2^r)) * view itw (start+i/(2*2^r)) = 1)
    (h : Scaled l c buf (stage l r start tw data)) :
    Scaled l (2*c) (invStage l r start itw buf) data := by
  refine ⟨inv_len _ _ _ _ _,?_⟩
  intro i hi
  let t := 2^r
  let g := i/(2*t)
  let a := g*(2*t)+i%t
  have ht : 0 < t := by dsimp [t]; positivity
  have bounds := NativeGoldNtt.pair_addresses l r hr ⟨i,hi⟩
  change a < 2^l ∧ a+t < 2^l at bounds
  obtain ⟨lo,high⟩ := butterfly l r start g (i%t) tw data (Nat.mod_lt _ ht) bounds.2
  have h1 := (h.2 a bounds.1).trans (congrArg (c * ·) lo)
  have h2 := (h.2 (a+t) bounds.2).trans (congrArg (c * ·) high)
  have idx : i = a + i/t%2*t := by
    have div : g = i/t/2 := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm t]
    have e := Nat.mod_add_div (i/t) 2
    calc
      _ = i%t + (i/t)*t := by rw [Nat.mul_comm (i/t),Nat.mod_add_div]
      _ = i%t + (i/t%2 + 2*g)*t := by rw [div,e]
      _ = _ := by unfold a; ring
  rw [view,List.getElem?_eq_getElem (by rw [inv_len]; exact hi),Option.getD_some]
  simp only [invStage,List.getElem_map,List.getElem_range]
  by_cases bit : i/t%2 = 0
  · have eq : i = a := by simpa only [bit,zero_mul,add_zero] using idx
    dsimp only [t] at bit
    simp only [invEntry,bit,ite_true,add_value]
    change view buf a + view buf (a+t) = _
    rw [h1,h2,show view data i = view data a from congrArg (view data) eq]
    ring
  · have one : i/t%2 = 1 := by omega
    have eq : i = a+t := by simpa only [one,one_mul] using idx
    dsimp only [t] at bit
    simp only [invEntry,ite_eq_right bit,mul_value,sub_value]
    change (view buf a - view buf (a+t)) * view itw (start+g) = _
    rw [h1,h2,show view data i = view data (a+t) from congrArg (view data) eq]
    have w : view tw (start+g) * view itw (start+g) = 1 := recip i hi
    linear_combination 2*c*view data (a+t) * w

def invBreadth (l d half : ℕ) (tw : List Word) : ℕ → List Word → List Word
  | 0,data => data
  | r+1,data =>
    let m := 2^(l-(r+1))
    invStage l r (m*2^d+half*m) tw (invBreadth l d half tw r data)

def invDepth : (l d half : ℕ) → List Word → List Word → List Word
  | 0,d,half,tw,data => invBreadth 0 d half tw 0 data
  | l+1,d,half,tw,data =>
    if l+1 ≤ 10 then invBreadth (l+1) d half tw (l+1) data
    else invStage (l+1) l (2^d+half) tw
      (invDepth l (d+1) (half*2) tw (data.take (2^l)) ++
       invDepth l (d+1) (half*2+1) tw (data.drop (2^l)))



include built in
theorem cancel_breadth (l d half r : ℕ) (data : List Word)
    (size : data.length = 2^l) (sum : l+d = n) (hh : half < 2^d) (hr : r ≤ l) :
    Scaled l (2^r) (invBreadth l d half (stored t) r
      (breadth l d half (twiddles n (rootWord t built)) r data)) data := by
  induction r generalizing data with
  | zero =>
    refine ⟨size,fun i _ => ?_⟩
    simp [invBreadth,breadth]
  | succ r ih =>
    rw [breadth, invBreadth,pow_succ']
    apply cancel_stage _ _ _ _ _ _ _ _ hr
    · intro i hi
      exact reciprocal built _ (sum ▸ NativeGoldNtt.twiddle_address l r d half hr hh ⟨i,hi⟩)
    · exact ih _ (NativeGoldNtt.stage_length _ _ _ _ _) (by omega)

theorem join_halves {l : ℕ} {c : Goldilocks} {xs ys data : List Word}
    (left : Scaled l c xs (data.take (2^l))) (right : Scaled l c ys (data.drop (2^l))) :
    Scaled (l+1) c (xs ++ ys) data := by
  refine ⟨by rw [List.length_append,left.1,right.1,pow_succ]; omega,?_⟩
  intro i hi
  by_cases h : i < 2^l
  · rw [NativeGoldNttMeaning.view_append_left l xs ys left.1 ⟨i,h⟩,left.2 _ h]
    simp only [view,List.getElem?_take,h,ite_true]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_succ] at hi
    rw [NativeGoldNttMeaning.view_append_right l j xs ys left.1,right.2 _ (by omega)]
    simp only [view,List.getElem?_drop]

include built in
theorem cancel_depth (l d half : ℕ) (data : List Word)
    (size : data.length = 2^l) (sum : l+d = n) (hh : half < 2^d) :
    Scaled l (2^l) (invDepth l d half (stored t)
      (depthFirst l d half (twiddles n (rootWord t built)) data)) data := by
  induction l generalizing d half data with
  | zero => exact cancel_breadth built _ _ _ _ _ size sum hh le_rfl
  | succ l ih =>
    rw [depthFirst,invDepth]
    split
    · exact cancel_breadth built _ _ _ _ _ size sum hh le_rfl
    · let mid := stage (l+1) l (2^d+half) (twiddles n (rootWord t built)) data
      have len : mid.length = 2^(l+1) := NativeGoldNtt.stage_length _ _ _ _ _
      have first : (mid.take (2^l)).length = 2^l := by rw [List.length_take,len,pow_succ]; omega
      have last : (mid.drop (2^l)).length = 2^l := by rw [List.length_drop,len,pow_succ]; omega
      have hlen := NativeGoldNtt.depthFirst_length l (d+1) (half*2) (twiddles n (rootWord t built)) _ first
      rw [pow_succ', List.take_left' hlen, List.drop_left' hlen]
      apply cancel_stage _ _ _ _ _ _ _ _ (Nat.lt_succ_self l)
      · intro i hi
        apply reciprocal built
        have bound := NativeGoldNtt.twiddle_address (l+1) l d half (Nat.lt_succ_self l) hh ⟨i,hi⟩
        simpa only [Nat.sub_self,pow_zero,one_mul,mul_one,sum] using bound
      · exact join_halves (ih _ _ _ first (by omega) (by rw [pow_succ]; omega))
          (ih _ _ _ last (by omega) (by rw [pow_succ]; omega))

theorem word_value (w : Word) : word (value w) = w :=
  Fin.ext (ZMod.val_natCast_of_lt w.isLt)

def encode (x : Slot n → Goldilocks) := List.ofFn (word ∘ x)

theorem encode_len (x : Slot n → Goldilocks) : (encode x).length = 2^n := List.length_ofFn

theorem encode_read (x : Slot n → Goldilocks) (i : Slot n) :
    view (encode x) i.val = x i := by
  rw [view,List.getElem?_eq_getElem (show i.val < (encode x).length by
    rw [encode_len]; exact i.isLt),Option.getD_some]
  simp only [encode,List.getElem_ofFn,Function.comp_apply,value_word]

include built in
theorem preimage (w : Slot n → Goldilocks) :
    depthFirst n 0 0 (twiddles n (rootWord t built)) (encode (baseInverse t w)) = encode w := by
  have eq := NativeGoldNttMeaning.depthFirst_value n (rootWord t built)
    (encode (baseInverse t w)) (encode_len _)
  have vr : value (rootWord t built) = (t.root.val : Goldilocks) := rfl
  rw [vr,NTTButterfly.negacyclic_evaluation _ _ (root_primitive _ _ built)] at eq
  have inv : NTTRowCheck.evaluation (NTTButterfly.nodes n (t.root.val : Goldilocks))
      (baseInverse t w) = w := by
    funext i
    apply (algebraMap Goldilocks K).injective
    have hi := congrFun (WhirVirtualNTT.forward_inverse built (embed ∘ w)) i
    change embed (∑ j : Slot n, baseInverse t w j *
      NTTButterfly.nodes n (t.root.val : Goldilocks) i ^ j.val) = embed (w i)
    simpa only [baseInverse,WhirVirtualNTT.forward,WhirVirtualNTT.inverse,WhirVirtualNTT.node,
      map_sum,map_mul,map_pow,map_div₀,map_natCast,Function.comp_apply] using hi
  have read : (fun i : Slot n => view (encode (baseInverse t w)) i.val) = baseInverse t w :=
    funext (encode_read _)
  rw [read,inv] at eq
  have h := congrArg (List.map word) eq
  simpa only [List.map_map,show word ∘ value = id from funext word_value,
    List.map_id,List.map_ofFn,encode] using h

def normalize (t : Table) (x : Word) :=
  NativeGoldSolinas.mul x (word (t.plan.nInverse.val : Goldilocks))

def run (n : ℕ) (t : Table) (xs : List Word) :=
  (invDepth n 0 0 (stored t) xs).map (normalize t)

include built in
theorem inverse_exact (w : Slot n → Goldilocks) :
    run n t (encode w) = encode (baseInverse t w) := by
  have h := cancel_depth built n 0 0 (encode (baseInverse t w)) (encode_len _) rfl (by decide)
  rw [preimage built w] at h
  apply List.ext_getElem (by rw [run,List.length_map,h.1,encode_len])
  intro i hi hj
  have lt : i < 2^n := by rwa [encode_len] at hj
  have eq := h.2 i lt
  rw [view,view,List.getElem?_eq_getElem (by rw [h.1]; exact lt),
    List.getElem?_eq_getElem hj,Option.getD_some,Option.getD_some] at eq
  simp only [run,List.getElem_map]
  apply Function.LeftInverse.injective (show Function.LeftInverse word value from word_value)
  have scale := (plan_certified _ _ built).inverseField
  rw [Nat.cast_pow,Nat.cast_ofNat] at scale
  rw [normalize,mul_value,value_word,eq,mul_comm (2^n : Goldilocks),mul_assoc,scale,mul_one]

def lane (t : Table) (w : Slot n → Goldilocks) (j : Slot n) :=
  let data := run n t (encode w)
  if j.val = 0 then view data 0 * ((2^n : ℕ) : Goldilocks)
  else view data (2^n-j.val) * -((2^n : ℕ) : Goldilocks)

include built in
theorem lane_exact (w : Slot n → Goldilocks) :
    lane t w = WhirVirtualNTT.lane t w := by
  funext j
  unfold lane WhirVirtualNTT.lane
  rw [inverse_exact built]
  dsimp only
  split
  · rename_i h
    rw [← h,encode_read]
  · rename_i h
    rw [encode_read _ ⟨2^n-j.val,Nat.sub_lt (by positivity) (Nat.pos_of_ne_zero h)⟩]

noncomputable def extension (t : Table) (w : Slot n → K) (j : Slot n) :=
  ∑ d, lane t (fun i => WhirGoldFour.basis.repr (w i) d) j • WhirGoldFour.basis d

include built in
theorem extension_exact (w : Slot n → K) : extension t w = WhirVirtualNTT.transpose t w := by
  rw [← WhirVirtualNTT.coords_eq built]
  funext j
  simp only [extension,lane_exact built,WhirVirtualNTT.coords]

include built in
theorem canonical_input (xs : List GoldWord) (len : xs.length = 2^n) :
    run n t (xs.map NativeGoldSolinas.canonical) =
      encode (baseInverse t (fun i : Slot n => goldValue (xs[i.val]?.getD 0))) := by
  rw [← inverse_exact built]
  congr 1
  apply List.ext_getElem (by rw [List.length_map,len,encode_len])
  intro i hi hj
  have h : i < xs.length := by simpa only [List.length_map] using hi
  simp only [encode,List.getElem_map,List.getElem_ofFn,Function.comp_apply,
    List.getElem?_eq_getElem h,Option.getD_some,← NativeGoldSolinas.canonical_value,word_value]

/-- Functional updates for the in-place base-field path. Each loop iteration
reads both previous entries before writing either of the scaled values. -/
def swaps (N : ℕ) (x : ℕ → Goldilocks) : ℕ → ℕ → Goldilocks
  | 0 => fun i => if i = 0 then x i * N else x i
  | k+1 =>
    let old := swaps N x k
    fun i => if i = k+1 then old (N-(k+1)) * -(N : Goldilocks)
      else if i = N-(k+1) then old (k+1) * -(N : Goldilocks)
      else old i

theorem swaps_exact (N : ℕ) (x : ℕ → Goldilocks) (k : ℕ) (hk : 2*k < N)
    (i : ℕ) (hi : i < N) :
    swaps N x k i = if i = 0 then x i * N
      else if i ≤ k ∨ N-k ≤ i then x (N-i) * -(N : Goldilocks) else x i := by
  induction k generalizing i with
  | zero =>
    simp only [swaps]
    split
    · rfl
    · rw [ite_eq_right (by omega : ¬(i ≤ 0 ∨ N-0 ≤ i))]
  | succ k ih =>
    rw [swaps]
    dsimp only
    split
    · rename_i e
      subst i
      rw [ih (by omega) _ (by omega),ite_eq_right (by omega : N-(k+1) ≠ 0),
        ite_eq_right (by omega : ¬(N-(k+1) ≤ k ∨ N-k ≤ N-(k+1))),
        ite_eq_right (by omega : k+1 ≠ 0),ite_eq_left (Or.inl le_rfl)]
    · split
      · rename_i e
        subst i
        rw [ih (by omega) _ (by omega),ite_eq_right (by omega : k+1 ≠ 0),
          ite_eq_right (by omega : ¬(k+1 ≤ k ∨ N-k ≤ k+1)),
          ite_eq_right (by omega : N-(k+1) ≠ 0),ite_eq_left (Or.inr le_rfl),
          Nat.sub_sub_self (by omega)]
      · rw [ih (by omega) i hi]
        simp only [show (i ≤ k ∨ N-k ≤ i) ↔ (i ≤ k+1 ∨ N-(k+1) ≤ i) by omega]

def base (t : Table) (w : Slot n → Goldilocks) (j : Slot n) :=
  let N := 2^n
  let half := N/2
  let a := swaps N (view (run n t (encode w))) (half-1)
  if 0 < half ∧ j.val = half then a half * -(N : Goldilocks) else a j.val

include built in
theorem base_exact (w : Slot n → Goldilocks) : base t w = WhirVirtualNTT.lane t w := by
  rw [← lane_exact built]
  funext j
  unfold base lane
  dsimp only
  have pos : 0 < 2^n := by positivity
  have hj := j.isLt
  have parity : 2^n = 1 ∨ 2^n = 2*(2^n/2) := by
    cases n with
    | zero => exact Or.inl rfl
    | succ m => right; rw [pow_succ]; omega
  split
  · rename_i h
    rw [swaps_exact _ _ _ (by omega) _ (by omega),ite_eq_right (by omega : 2^n/2 ≠ 0),
      ite_eq_right (by omega : ¬(2^n/2 ≤ 2^n/2-1 ∨ 2^n-(2^n/2-1) ≤ 2^n/2)),
      ite_eq_right (by omega : j.val ≠ 0),show 2^n-j.val = 2^n/2 by omega]
  · rw [swaps_exact _ _ _ (by omega) _ hj]
    split
    · rename_i e
      rw [e]
    · rw [ite_eq_left (by omega : j.val ≤ 2^n/2-1 ∨ 2^n-(2^n/2-1) ≤ j.val)]

noncomputable def baseLanes (t : Table) (w : Slot n → K) (j : Slot n) :=
  ∑ d, base t (fun i => WhirGoldFour.basis.repr (w i) d) j • WhirGoldFour.basis d

include built in
theorem base_lanes_exact (w : Slot n → K) : baseLanes t w = WhirVirtualNTT.transpose t w := by
  rw [← WhirVirtualNTT.coords_eq built]
  funext j
  simp only [baseLanes,base_exact built,WhirVirtualNTT.coords]

end FormalProof4FHE.HasteBoots.NativeGoldNttInverse
