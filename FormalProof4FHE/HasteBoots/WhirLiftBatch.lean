module
public import FormalProof4FHE.HasteBoots.WhirGamma
public import FormalProof4FHE.HasteBoots.WhirMaskedTail

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftBatch
open WhirGoldFour (K)
open WhirBooleanRows WhirRowClaims WhirSharedMachine WhirClassicalRounds
open WhirGamma WhirAgreement WhirParameters WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open InputIndexedOracle MeasureTheory Polynomial Finset
open scoped Classical
noncomputable section

abbrev Row (n : ℕ) := Word n × Claim 2
variable {d b j n m : ℕ} {agr : ℚ}

/-- The pre-fold row contains the weighted claim after subtracting
its individual blinding value. -/
def unblind (r : Row n) (pad : K) : Row n :=
  (r.1,r.2.1-pad,r.2.2)

theorem unblind_fold (base : Row n) (rows : Fin m → Row n)
    (mask : K) (pads t : Fin m → K) :
    unblind base mask + mix (fun i => unblind (rows i) (pads i)) t =
      unblind (base + mix rows t) (mask + ∑ i, t i * pads i) := by
  simp only [unblind,mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,
    Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext
  · simp [Prod.fst_sum]
  apply Prod.ext
  · simp only [Prod.snd_add,Prod.fst_add,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_sub,sum_sub_distrib]
    abel
  · simp [Prod.snd_sum]

def valid (d k A : ℕ) (xs : Word n) (w : ℕ → K) (alpha : Fin 2 → K) (r : Row n) :=
  ∃ p : K[X], p.natDegree < k ∧ A ≤ (matchesAt xs r.1 p).card ∧
    weight d w p = r.2.1 ∧ ∀ i, p.eval (alpha i) = r.2.2 i

/-- The inner sumcheck target after subtracting the opened tail. -/
def inner (d j A : ℕ) (xs : Word n) (w : ℕ → K) (alpha : Fin 2 → K) (v : Row n) (g h : K) :=
  ∃ p tail : K[X], p.natDegree < 2^d ∧ (tail.natDegree < j ∨ tail = 0) ∧
    A ≤ (matchesAt xs (fun i => v.1 i - xs i ^ (2^d) * tail.eval (xs i)) p).card ∧
    dot d (decode d p.coeff)
        (fun i => w i + (g * table (alpha 0) d i + h * table (alpha 1) d i)) =
      v.2.1 + g * (v.2.2 0 - (alpha 0)^(2^d) * tail.eval (alpha 0)) +
        h * (v.2.2 1 - (alpha 1)^(2^d) * tail.eval (alpha 1))

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (L q : ℕ)

def allowance (b q : ℕ) := (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) +
  (WhirGamma.risk q + WhirGamma.risk q)

def Sound (d j b A : ℕ) (xs : Word (2^b)) (m : ℕ)
    (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b)) :=
  ∃ exc : Set World, law exc ≤ allowance b q ∧
    ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
      pre.length = L →
      chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
      completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
      completed profile secondTag post final h (shared u) (history step q start u).2 →
      let v := fun i : Fin m => rows pre i.val
      let good := valid d (2^d+j) A xs (w pre) (alpha pre)
      (¬ good (init pre) ∨ ∃ i, ¬ good (v i)) →
        ¬ inner d j A xs (w pre) (alpha pre) (init pre + mix v t) g h

theorem sound (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b)) :
    Sound step start profile L q d j b c.A (WhirDomain.points b root shift) m w alpha init rows := by
  let xs := WhirDomain.points b root shift
  have dist : Function.Injective xs := WhirDomain.checked (by omega) pos half
  let list := fun (_ : Input) (v : Row (2^b)) =>
    WhirCandidateLedger.fromCertificate (a := b) (β := 0) c limit bits xs v.1 dist
  let base := fun (key : Input) (v : Row (2^b)) (p : K[X]) =>
    weight d (w (key.take L)) p - v.2.1
  let deepGap := fun (i : Fin 2) (key : Input) (v : Row (2^b)) (p : K[X]) =>
    p.eval (alpha (key.take L) i) - v.2.2 i
  obtain ⟨ex1,s1,ok1⟩ := WhirRowClaims.correlated step start profile multiLabel L q
    c (by omega) ok root shift pos half (fun pre => measurements (weight d (w pre)) (alpha pre)) init rows
  obtain ⟨ex2,s2,ok2⟩ := WhirGamma.two step start profile q multiLabel L m rows init
    list base (deepGap 0) (deepGap 1)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out pre last suffix post final t g h len runs d1 d2 v good bad
  rintro ⟨p,tail,dp,dt,hit,sigma⟩
  let y := init pre + mix v t
  let P := WhirMaskedTail.restore d p tail
  have deg : P.natDegree < 2^d+j := WhirMaskedTail.degree p tail dp dt
  rw [WhirMaskedTail.positions] at hit
  have size : c.A ≤ (matchesAt xs y.1 P).card := hit
  have listed : (list (last ++ suffix) y).accepts P :=
    ⟨deg,_,size,fun _ hi => (mem_filter.mp hi).2⟩
  have old := (folded_eq profile multiLabel L m rows init len runs suffix).1
  have gap : base (last ++ suffix) y P + g*deepGap 0 (last ++ suffix) y P +
      h*deepGap 1 (last ++ suffix) y P = 0 := by
    simp only [base,deepGap,old]
    exact (WhirMaskedTail.sigma p tail dp _ _ _ _ _ _ _ _).mp sigma
  have together := ok2 u (fun x => out (Or.inr x)) pre last suffix post final t g h len runs d1 d2 P listed gap
  simp only [base,deepGap,old,sub_eq_zero] at together
  have certified : measurements (weight d (w pre)) (alpha pre) P = y.2 := by
    rw [measures]
    refine ⟨together.1,?_⟩
    intro i
    fin_cases i
    · exact together.2.1
    · exact together.2.2
  obtain ⟨a,r,da,ha,hr,_,same⟩ := ok1 u (fun x => out (Or.inl x)) m pre t len
    (draws_of_chain profile multiLabel m runs) P deg size certified
  rcases bad with no|⟨i,no⟩
  · refine no ⟨a,da,size.trans (card_le_card ?_),(measures _ _ _ _).mp ha⟩
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,((same j).mp hj).1⟩
  · refine no ⟨r i,(hr i).1,size.trans (card_le_card ?_),(measures _ _ _ _).mp (hr i).2⟩
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,((same j).mp hj).2 i⟩

theorem numeric (bits : b ≤ 20) : allowance b q ≤ (q : ENNReal) * (1 / 2^183) := by
  have nz : 0 < goldExt4Size := by decide +kernel
  unfold allowance WhirGamma.risk
  rw [← mul_add,← mul_add,← ENNReal.add_div,← ENNReal.add_div]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm (1 / 2^183 : ENNReal), ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  have le : (2^b)^2 * 2^32 ≤ (2^20)^2 * 2^32 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) bits) 2)
  have h : (2^b)^2 * 2^32 - 1 + (2^36+2^36) ≤ (2^20)^2 * 2^32 + (2^36+2^36) := by omega
  exact_mod_cast (Nat.mul_le_mul_right (2^183) h).trans
    (show ((2^20)^2 * 2^32 + (2^36+2^36)) * 2^183 ≤ goldExt4Size by decide +kernel)

def Profile (d j b A : ℕ) :=
  ∀ (root : Goldilocks) (shift : ℕ), 0 < b+shift → root^(2^(b+shift-1)) = -1 →
    ∀ (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
      (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b)),
      Sound step start profile L q d j b A (WhirDomain.points b root shift) m w alpha init rows

theorem scheduled :
    Profile step start profile L q 18 0 20 (main13 ⟨0,by decide +kernel⟩).A ∧
    Profile step start profile L q 18 228 20 (main14 ⟨0,by decide +kernel⟩).A ∧
    Profile step start profile L q 11 0 13 (key13 ⟨0,by decide +kernel⟩).A ∧
    Profile step start profile L q 12 0 14 (key14 ⟨0,by decide +kernel⟩).A ∧
    Profile step start profile L q 15 0 17 (aux14 ⟨0,by decide +kernel⟩).A := by
  obtain ⟨a,b,c,e,f⟩ := WhirOrdinary.all_checked
  exact ⟨sound step start profile L q (d := 18) (j := 0) (b := 20) (main13 ⟨0,by decide +kernel⟩)
      (by decide) (by decide +kernel) (a ⟨0,by decide +kernel⟩),
    sound step start profile L q (d := 18) (j := 228) (b := 20) (main14 ⟨0,by decide +kernel⟩)
      (by decide) (by decide +kernel) (b ⟨0,by decide +kernel⟩),
    sound step start profile L q (d := 11) (j := 0) (b := 13) (key13 ⟨0,by decide +kernel⟩)
      (by decide) (by decide +kernel) (c ⟨0,by decide +kernel⟩),
    sound step start profile L q (d := 12) (j := 0) (b := 14) (key14 ⟨0,by decide +kernel⟩)
      (by decide) (by decide +kernel) (e ⟨0,by decide +kernel⟩),
    sound step start profile L q (d := 15) (j := 0) (b := 17) (aux14 ⟨0,by decide +kernel⟩)
      (by decide) (by decide +kernel) (f ⟨0,by decide +kernel⟩)⟩

/-- Single-root verifier, with one DEEP challenge and no tail. -/
theorem single (c : Certificate (2^b) (2^d) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → K)
    (rows : Input → ℕ → Word (2^b) × Claim 1) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size)
        + WhirGamma.risk q ∧
      ∀ u ∉ exc, ∀ (pre last post : Input) (t : Fin m → K) (g : K), pre.length = L →
        chain profile singleLabel (shared u) (history step q start u).2 last m pre t →
        completed profile firstTag last post g (shared u) (history step q start u).2 →
        let v := fun i : Fin m => rows pre i.val
        let y := mix v t
        (∃ i, ¬ ∃ p : K[X], p.natDegree < 2^d ∧ c.A ≤ (matchesAt xs (v i).1 p).card ∧
            satisfies d (w pre) (fun _ => alpha pre) p (v i).2) →
        ¬ ∃ p : K[X], p.natDegree < 2^d ∧ c.A ≤ (matchesAt xs y.1 p).card ∧
          dot d (decode d p.coeff) (fun i => w pre i + g * table (alpha pre) d i) =
            y.2.1 + g * y.2.2 0 := by
  intro xs
  have dist : Function.Injective xs := WhirDomain.checked (by omega) pos half
  let list := fun (_ : Input) (v : Word (2^b) × Claim 1) =>
    WhirCandidateLedger.fromCertificate (a := b) (β := 0) c limit bits xs v.1 dist
  let a := fun (key : Input) (v : Word (2^b) × Claim 1) (p : K[X]) =>
    weight d (w (key.take L)) p - v.2.1
  let b' := fun (key : Input) (v : Word (2^b) × Claim 1) (p : K[X]) =>
    p.eval (alpha (key.take L)) - v.2.2 0
  obtain ⟨ex1,s1,ok1⟩ := false_row step start profile singleLabel L q c (by omega) ok
    root shift pos half w (fun pre _ => alpha pre) (fun _ => 0) rows
  obtain ⟨ex2,s2,ok2⟩ := trials step start profile q firstTag
    (WhirGamma.folded profile singleLabel L m rows (fun _ => 0))
    (fun _ _ => WhirRowReplay.replay _ _ _ _ _ _ _ _)
    (fun f pre u => folded_safe profile singleLabel L m rows (fun _ => 0) f pre _
      (by rw [WhirRowReplay.key_length]; omega) u)
    (firstBad list a b') (2^36) (fun _ _ => WhirGamma.count _ _ _)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u outside pre last post t g len runs done v y bad
  rintro ⟨p,dp,size,eq⟩
  obtain ⟨old,stable⟩ := folded_eq profile singleLabel L m rows (fun _ => 0) len runs []
  simp only [List.append_nil,zero_add] at stable old
  have good := ok2 u (fun x => outside (Or.inr x)) last g
    (completed_observed step start profile q done) y stable
  rw [batch p dp] at eq
  have deepOk : p.eval (alpha pre) = y.2.2 0 := by
    by_contra ne
    apply good
    refine ⟨p,⟨dp,_,size,fun _ hi => (mem_filter.mp hi).2⟩,?_,?_⟩
    · simp only [b',old,ne_eq,sub_eq_zero]
      exact ne
    · simp only [a,b',old]
      linear_combination eq
  rw [deepOk] at eq
  have weightOk := add_right_cancel eq
  have reject := ok1 u (fun x => outside (Or.inl x)) m pre t len
    (draws_of_chain profile singleLabel m runs) (Or.inr bad)
  simp only [zero_add] at reject
  apply reject
  refine ⟨p,dp,size,(equivalent _ _ _ dp _).mp ?_⟩
  rw [measures]
  exact ⟨weightOk,fun i => by rw [Subsingleton.elim i 0]; exact deepOk⟩

/-- Blinded wire values. The aggregate OTP may be supplied after the
row challenges. Only a mismatch with the authenticated aggregate is
left as an alternative to a false inner claim. -/
theorem blinded (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b))
    (mask : Input → K) (pads : Input → ℕ → K) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^183) ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h otp : K),
        pre.length = L →
        chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
        completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed profile secondTag post final h (shared u) (history step q start u).2 →
        let v := fun i : Fin m => rows pre i.val
        let good := valid d (2^d+j) c.A xs (w pre) (alpha pre)
        (¬ good (unblind (init pre) (mask pre)) ∨ ∃ i, ¬ good (unblind (v i) (pads pre i.val))) →
        otp ≠ mask pre + ∑ i, t i * pads pre i.val ∨
          ¬ inner d j c.A xs (w pre) (alpha pre) (unblind (init pre + mix v t) otp) g h := by
  intro xs
  obtain ⟨exc,sz,result⟩ := sound step start profile L q c bits limit ok root shift pos half
    m w alpha (fun pre => unblind (init pre) (mask pre))
    (fun pre i => unblind (rows pre i) (pads pre i))
  refine ⟨exc,sz.trans (numeric q bits),?_⟩
  intro u outside pre last suffix post final t g h otp len runs d1 d2 v good bad
  by_cases same : otp = mask pre + ∑ i, t i * pads pre i.val
  · right
    rw [same,← unblind_fold (init pre) v (mask pre) (fun i => pads pre i.val) t]
    exact result u outside pre last suffix post final t g h len runs d1 d2 bad
  · exact Or.inl same

end
end FormalProof4FHE.HasteBoots.WhirLiftBatch
