module
public import FormalProof4FHE.HasteBoots.WhirRowClaims

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBooleanRows
open Finset Polynomial
noncomputable section

variable {F : Type} [Field F]

def join (d : ℕ) (lo hi : ℕ → F) (i : ℕ) :=
  if i < 2^d then lo i else hi (i-2^d)

omit [Field F] in
theorem left {d i : ℕ} (lt : i < 2^d) (lo hi : ℕ → F) :
    join d lo hi i = lo i := by simp [join,lt]

omit [Field F] in
theorem right (d i : ℕ) (lo hi : ℕ → F) :
    join d lo hi (2^d+i) = hi i := by simp [join]

/-- The serial transform subtracts the low half from the high half
after the smaller strides have been processed within each half. -/
def encode : ℕ → (ℕ → F) → ℕ → F
  | 0, y => y
  | d+1, y =>
    let lo := encode d y
    let hi := encode d (fun i => y (2^d+i))
    join d lo (hi-lo)

def decode : ℕ → (ℕ → F) → ℕ → F
  | 0, c => c
  | d+1, c =>
    let lo := decode d c
    let hi := decode d (fun i => c (2^d+i))
    join d lo (hi+lo)

variable {d : ℕ}

theorem linear (d : ℕ) (c e : ℕ → F) (z : F) (i : ℕ) :
    decode d (c + z • e) i = decode d c i + z * decode d e i := by
  induction d generalizing c e i with
  | zero => rfl
  | succ d ih =>
    have shift : (fun j => (c + z • e) (2^d+j)) =
        (fun j => c (2^d+j)) + z • (fun j => e (2^d+j)) := rfl
    rw [decode,shift]
    simp only [decode,join,Pi.add_apply]
    split
    · exact ih _ _ _
    · rw [ih,ih]; ring

theorem decode_congr (d : ℕ) {c e : ℕ → F} (same : ∀ i < 2^d, c i = e i) :
    ∀ i < 2^d, decode d c i = decode d e i := by
  induction d generalizing c e with
  | zero => exact same
  | succ d ih =>
    rw [pow_succ] at same ⊢
    intro i hi
    simp only [decode,join,Pi.add_apply]
    split
    · exact ih (fun j hj => same j (by omega)) i (by omega)
    · rw [ih (c := fun j => c (2^d+j)) (e := fun j => e (2^d+j))
        (fun j hj => same _ (by omega)) _ (by omega),ih (fun j hj => same j (by omega)) _ (by omega)]

theorem decode_encode (d : ℕ) (y : ℕ → F) (i : ℕ) (lt : i < 2^d) :
    decode d (encode d y) i = y i := by
  induction d generalizing y i with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ] at lt
    let v := fun j => y (2^d+j)
    let a := encode d y
    let b := encode d v
    have low (j) (hj : j < 2^d) : decode d (join d a (b-a)) j = y j :=
      (decode_congr d (fun _ h => left h a (b-a)) j hj).trans (ih _ j hj)
    change join d (decode d (join d a (b-a)))
      (decode d (fun j => join d a (b-a) (2^d+j)) + decode d (join d a (b-a))) i = y i
    by_cases h : i < 2^d
    · rw [left h,low i h]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have hj : j < 2^d := by omega
      have eq : b-a = b + (-1 : F) • a := by simp [sub_eq_add_neg]
      rw [right,Pi.add_apply,low j hj,show (fun l => join d a (b-a) (2^d+l)) = b-a from
        funext (fun l => right _ _ _ _),eq,linear]
      unfold b a
      rw [ih v j hj,ih y j hj]
      simp [v]

theorem encode_decode (d : ℕ) (c : ℕ → F) (i : ℕ) (lt : i < 2^d) :
    encode d (decode d c) i = c i := by
  induction d generalizing c i with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ] at lt
    let e := fun j => c (2^d+j)
    have lo (j) (hj : j < 2^d) : encode d (decode (d+1) c) j = c j := by
      have aux (n : ℕ) {x y : ℕ → F} (same : ∀ l < 2^n, x l = y l) :
          ∀ l < 2^n, encode n x l = encode n y l := by
        induction n generalizing x y with
        | zero => exact same
        | succ n recH =>
          rw [pow_succ] at same ⊢
          intro l hl
          simp only [encode,join,Pi.sub_apply]
          split
          · exact recH (fun k hk => same k (by omega)) l (by omega)
          · rw [recH (x := fun j => x (2^n+j)) (y := fun j => y (2^n+j))
              (fun k hk => same _ (by omega)) _ (by omega),recH (fun k hk => same k (by omega)) _ (by omega)]
      exact (aux d (x := decode (d+1) c) (y := decode d c)
        (fun _ h => left h _ _) j hj).trans (ih _ j hj)
    rw [encode]
    by_cases h : i < 2^d
    · rw [left h,lo i h]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have hj : j < 2^d := by omega
      have hi : (fun l => decode (d+1) c (2^d+l)) = decode d (e + (1:F) • c) := by
        funext l
        rw [decode,right,Pi.add_apply,linear,one_mul]
      rw [right,Pi.sub_apply,lo j hj,hi,ih _ j hj,Pi.add_apply,one_smul,add_sub_cancel_right]

/-- Equality weights at (z,z²,z⁴,...) in little-endian bit order. -/
def table (z : F) : ℕ → ℕ → F
  | 0 => fun _ => 1
  | h+1 => join h (fun i => table z h i * (1-z^(2^h))) (fun i => table z h i * z^(2^h))

def dot (d : ℕ) (v w : ℕ → F) := ∑ i ∈ range (2^d), v i * w i

theorem power (d : ℕ) (z : F) (c : ℕ → F) :
    dot d (decode d c) (table z d) = ∑ i ∈ range (2^d), c i * z^i := by
  induction d generalizing c with
  | zero => simp [dot,table,decode]
  | succ d ih =>
    let e := fun i => c (2^d+i)
    have pair : dot (d+1) (decode (d+1) c) (table z (d+1)) =
        dot d (decode d c) (table z d) + z^(2^d) * dot d (decode d e) (table z d) := by
      unfold dot
      rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      rw [decode,table,left lt,left lt,right,right,Pi.add_apply]
      unfold e
      ring
    rw [pair,ih,ih,pow_succ,mul_two,sum_range_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    unfold e
    ring

theorem deep_eval (p : F[X]) (degree : p.natDegree < 2^d) (z : F) :
    dot d (decode d p.coeff) (table z d) = p.eval z := by
  rw [power,Polynomial.eval_eq_sum_range' degree]

theorem decode_zero (d : ℕ) (i : ℕ) : decode d (0 : ℕ → F) i = 0 := by
  have h := linear d (0 : ℕ → F) 0 1 i
  simpa using h.symm

def weight (d : ℕ) (w : ℕ → F) : F[X] →ₗ[F] F where
  toFun p := dot d (decode d p.coeff) w
  map_add' p r := by
    have eq : ((p+r).coeff : ℕ → F) = (p.coeff : ℕ → F) + (1:F) • r.coeff := by funext; simp
    simp only [dot,eq,linear,one_mul,add_mul,sum_add_distrib]
  map_smul' z p := by
    have eq : (z • p).coeff = (0 : ℕ → F) + z • p.coeff := by funext; simp
    simp only [dot,eq,linear,decode_zero]
    simp only [zero_add,mul_assoc,RingHom.id_apply,smul_eq_mul,mul_sum]

/-- The equation obtained by adding the DEEP table to the evaluation
weights, before the initial sumcheck. -/
theorem batch (p : F[X]) (degree : p.natDegree < 2^d) (w : ℕ → F) (z gamma : F) :
    dot d (decode d p.coeff) (fun i => w i + gamma * table z d i) =
      weight d w p + gamma * p.eval z := by
  rw [← deep_eval p degree]
  change _ = dot d (decode d p.coeff) w + _
  unfold dot
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

open WhirGoldFour (K)
open WhirRowClaims WhirRowReplay WhirSharedMachine WhirClassicalRounds
open InputIndexedOracle WhirAgreement WhirParameters
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)

abbrev Claim (h : ℕ) := K × (Fin h → K)

def satisfies {h : ℕ} (d : ℕ) (w : ℕ → K) (alpha : Fin h → K)
    (p : K[X]) (v : Claim h) :=
  dot d (decode d p.coeff) w = v.1 ∧
    ∀ i, dot d (decode d p.coeff) (table (alpha i) d) = v.2 i

theorem equivalent {h : ℕ} (w : ℕ → K) (alpha : Fin h → K) (p : K[X])
    (degree : p.natDegree < 2^d) (v : Claim h) :
    measurements (weight d w) alpha p = v ↔ satisfies d w alpha p v := by
  rw [measures]
  simp only [satisfies,deep_eval p degree]
  rfl

/-- A single row with no close witness for all its linear claims
makes a simultaneously valid folded claim exceptional. -/
theorem false_row {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (tag : Input) (L q : ℕ)
    {b h : ℕ} {agr : ℚ} (c : Certificate (2^b) (2^d) agr)
    (width : b ≤ 32) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (w : Input → ℕ → K) (alpha : Input → Fin h → K)
    (init : Input → Word (2^b) × Claim h) (rows : Input → ℕ → Word (2^b) × Claim h) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ m (pre : Input) t, pre.length = L →
        Draws profile tag (shared u) (history step q start u).2 m pre t →
        let v := fun j : Fin m => rows pre j.val
        let folded := init pre + mix v t
        let valid := fun (y : Word (2^b) × Claim h) =>
          ∃ p : K[X], p.natDegree < 2^d ∧ c.A ≤ (matchesAt xs y.1 p).card ∧
            satisfies d (w pre) (alpha pre) p y.2
        (¬ valid (init pre) ∨ ∃ j, ¬ valid (v j)) → ¬ valid folded := by
  intro xs
  obtain ⟨exc,sz,sound⟩ := WhirRowClaims.correlated step start profile tag L q c width ok
    root shift pos half (fun pre => measurements (weight d (w pre)) (alpha pre)) init rows
  refine ⟨exc,sz,?_⟩
  intro u out m pre t len draws v folded valid bad
  rintro ⟨p,dp,size,hp⟩
  obtain ⟨a,r,da,ha,hr,_,same⟩ := sound u out m pre t len draws p dp size
    ((equivalent _ _ p dp _).mpr hp)
  rcases bad with no|⟨j,no⟩
  · refine no ⟨a,da,size.trans (card_le_card ?_),(equivalent _ _ _ da _).mp ha⟩
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,((same i).mp hi).1⟩
  · refine no ⟨r j,(hr j).1,size.trans (card_le_card ?_),
      (equivalent _ _ _ (hr j).1 _).mp (hr j).2⟩
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,((same i).mp hi).2 j⟩

end
end FormalProof4FHE.HasteBoots.WhirBooleanRows
