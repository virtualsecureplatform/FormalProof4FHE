module
public import FormalProof4FHE.HasteBoots.WhirAuxLinear

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxBatch
open WhirAuxLinear WhirPriorScalars WhirGamma WhirSharedMachine WhirRowReplay
open WhirGoldFour (K)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

def linTag := utf8 "AuxZkBatch gamma_lin v1"
def foldTag := utf8 "AuxZkBatch root fold gamma v1"
def betaTag := utf8 "AuxZkBatch stage beta v1"

variable {r n : ℕ} (profile : Digest)

theorem add_ready {plan : Fin r → Request} {pre post later tag : Input} {u : World}
    {log : List Observation} {z : K} {v : View r} {L : ℕ}
    (ready : Ready profile later plan u v)
    (done : completed profile tag pre post z (shared u) log)
    (len : pre.length = L) (enough : post.length ≤ later.length)
    (old : later.take L = pre) :
    Ready profile later (Fin.cons ⟨tag,L⟩ plan) u (Fin.cons z v) := by
  obtain ⟨f,st,hd,hz,_⟩ := done
  have size := (extension profile tag hd).1
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero,stop]
    rw [ite_eq_left (by omega),old]
    exact ⟨f,st,_,hd,hz⟩
  · simp only [Fin.cons_succ]
    exact ready j

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (L B : ℕ) (plan : Fin r → Request)
    (book : Input → View r → Ledger n)
    (terminal : Input → K → View r → Terminal)
    (cross : Input → K → K → View r → Cross)

def linBad (pre : Input) (v : View r) := trap (book pre v).coefficients

def rootBad (pre : Input) (v : View (r+1)) :=
  let old := back profile plan L (Fin.tail v)
  foldBad (book (pre.take L) old) (terminal pre (v 0) (Fin.tail v)) (v 0)

def stageBad (pre : Input) (v : View (r+2)) :=
  (cross pre (Fin.tail v 0) (v 0) (Fin.tail (Fin.tail v))).bad

def cost (n q : ℕ) := rate q n + (rate q 5 + rate q 3)

/-- Every completed chain may include arbitrary intervening messages.
The positions L and B are the pre-request lengths for gamma_lin
and gamma_fold. Remaining scalar requests use the same read plan. -/
theorem sound :
    ∃ exc : Set World, law exc ≤ cost n q ∧
    ∀ u ∉ exc, ∀ (pre p1 gap p2 suffix p3 : Input) (z g beta : K) (v : View r),
      let mid := p1 ++ gap
      let last := p2 ++ suffix
      let log := (history step q start u).2
      pre.length = L → mid.length = B →
      completed profile linTag pre p1 z (shared u) log →
      completed profile foldTag mid p2 g (shared u) log →
      completed profile betaTag last p3 beta (shared u) log →
      Ready profile last plan u v →
      let w := back profile plan B v
      let l := book pre (back profile plan L w)
      let t := terminal mid z w
      let x := cross last z g v
      t.rho ≠ 0 → x.Bound l t z g → x.checked beta →
      t.Consistent ∧ (∀ i, (l.equations i).value l.aux l.gate = 0) ∧ x.actual = x.sent := by
  let plan1 : Fin (r+1) → Request := Fin.cons ⟨linTag,L⟩ plan
  let plan2 : Fin (r+2) → Request := Fin.cons ⟨foldTag,B⟩ plan1
  obtain ⟨e1,b1,h1⟩ := charge profile step start q linTag plan (linBad book) n
    (fun _ _ => WhirAuxLinear.count _)
  obtain ⟨e2,b2,h2⟩ := charge profile step start q foldTag plan1 (rootBad profile L plan book terminal) 5
    (fun _ _ => fold_count _ _ _)
  obtain ⟨e3,b3,h3⟩ := charge profile step start q betaTag plan2 (stageBad cross) 3
    (fun _ _ => cross_count _)
  refine ⟨e1 ∪ (e2 ∪ e3),(measure_union_le _ _).trans (add_le_add b1
    ((measure_union_le _ _).trans (add_le_add b2 b3))),?_⟩
  intro u out pre p1 gap p2 suffix p3 z g beta v mid last log len size d1 d2 d3 ready w l t x nz bound eq
  have shape {a b label : Input} {y : K}
      (done : completed profile label a b y (shared u) log) (suf : Input) :
      a.length ≤ b.length ∧ (b ++ suf).take a.length = a := by
    obtain ⟨_,_,hd,_⟩ := done
    obtain ⟨h,e⟩ := extension profile label hd
    exact ⟨by omega,by rw [List.take_append_of_le_length (by omega),e]⟩
  obtain ⟨le1,old1⟩ := shape d1 gap
  obtain ⟨le2,old2⟩ := shape d2 suffix
  rw [len] at old1
  rw [size] at old2
  have enough1 : p1.length ≤ mid.length := by simp [mid]
  have enough2 : p2.length ≤ last.length := by simp [last]
  have midReady : Ready profile mid plan u w := by
    have h := truncate profile ready B (by omega)
    rwa [show last.take B = mid from old2] at h
  have early : Ready profile pre plan u (back profile plan L w) := by
    have h := truncate profile midReady L (by omega)
    rwa [show mid.take L = pre from old1] at h
  have firstReady := add_ready profile midReady d1 len enough1 old1
  have old : last.take L = pre := by
    have h := congrArg (List.take L) (show last.take B = mid from old2)
    rw [List.take_take,min_eq_left (show L ≤ B by omega)] at h
    exact h.trans old1
  have lastReady := add_ready profile
    (add_ready profile ready d1 len (by omega) old) d2 size enough2 old2
  refine extract l t x z g beta nz bound eq
    (h1 u (fun h => out (Or.inl h)) pre p1 z d1 _ early) ?_ ?_
  · have clean := h2 u (fun h => out (Or.inr (Or.inl h))) mid p2 g d2 _ firstReady
    simpa only [rootBad,show mid.take L = pre from old1,Fin.cons_zero,Fin.tail_cons] using clean
  · have clean := h3 u (fun h => out (Or.inr (Or.inr h))) last p3 beta d3 _ lastReady
    simpa only [stageBad,Fin.cons_zero,Fin.tail_cons] using clean

open WhirParameters (goldExt4Size)

theorem numeric (limit : n ≤ 2048) : cost n q ≤ (q : ENNReal) * (1 / 2^244) := by
  have nz : 0 < goldExt4Size := by decide +kernel
  unfold cost rate
  rw [← mul_add,← mul_add,← ENNReal.add_div,← ENNReal.add_div]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^244 : ENNReal),← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (Nat.mul_le_mul_right (2^244) (Nat.add_le_add_right limit (5+3))).trans
    (show (2048+(5+3))*2^244 ≤ goldExt4Size by decide +kernel)

open WhirOtp WhirLiftBatch WhirClassicalRounds WhirRowSearch WhirAgreement
open NativeFields (Goldilocks)

/-- One shared weight vector is opened against four base-field rows. -/
def Opened (x : Cross) (beta : K) : Prop :=
  ∃ (d : ℕ) (rows : Fin 4 → Fin d → Goldilocks) (weights : Fin 4 → Fin d → K),
    (∀ u s, x.actual u s = ∑ j, rows u j • weights s j) ∧
    ∀ u, (∑ j, rows u j • combine (fun s => weights s j) beta) = combine (x.sent u) beta

theorem opened_checked {x : Cross} {beta : K} (h : Opened x beta) : x.checked beta := by
  obtain ⟨d,rows,weights,entries,opened⟩ := h
  intro u
  rw [← opened u]
  simp only [combine,entries,Finset.mul_sum,Finset.smul_sum,mul_smul_comm]
  exact Finset.sum_comm

/-- Receipt for a batch containing the specified OTP equation. No equality
of pads or individual linear evaluations is required. -/
def Clears (u : World) (mem : Memory) (ts : Terms) (rhs : K)
    (opening : Cross → K → Prop := Opened) : Prop :=
    ∃ (pre p1 gap p2 suffix p3 : Input) (z g beta : K) (v : View r),
      let mid := p1 ++ gap
      let last := p2 ++ suffix
      let log := (history step q start u).2
      pre.length = L ∧ mid.length = B ∧
      completed profile linTag pre p1 z (shared u) log ∧
      completed profile foldTag mid p2 g (shared u) log ∧
      completed profile betaTag last p3 beta (shared u) log ∧
      Ready profile last plan u v ∧
      let w := back profile plan B v
      let l := book pre (back profile plan L w)
      let t := terminal mid z w
      let x := cross last z g v
      t.rho ≠ 0 ∧ x.Bound l t z g ∧ opening x beta ∧
      l.aux = mem ∧ ∃ i, l.equations i = WhirAuxLinear.otp ts rhs

/-- Both protocols run against the same oracle and query log. -/
theorem combined {s b d j : ℕ} {agr : ℚ} (liftProfile : Digest) (liftL : ℕ)
    (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b))
    (mem : Input → Memory) (off : Input → ℕ) (beta : Input → K)
    (terms : Input → ℕ → Fin s → Terms) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^183) + cost n q ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h otp : K),
        pre.length = liftL →
        chain liftProfile multiLabel (shared u) (history step q start u).2 last m pre t →
        completed liftProfile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed liftProfile secondTag post final h (shared u) (history step q start u).2 →
        let v := fun i : Fin m => rows pre i.val
        let good := valid d (2^d+j) c.A xs (w pre) (alpha pre)
        (¬ good (unblind (init pre) (pad (mem pre) (off pre))) ∨ ∃ i, ¬ good (unblind (v i) (rowPad (mem pre) (beta pre) (terms pre) i.val))) →
        Clears profile step start q L B plan book terminal cross u (mem pre)
          (wire (off pre) (beta pre) (terms pre) t) otp →
          ¬ inner d j c.A xs (w pre) (alpha pre) (unblind (init pre + mix v t) otp) g h := by
  intro xs
  obtain ⟨e1,b1,h1⟩ := WhirOtp.authenticated step start liftProfile liftL q c bits limit ok
    root shift pos half m w alpha init rows mem off beta terms
  obtain ⟨e2,b2,h2⟩ := sound profile step start q L B plan book terminal cross
  refine ⟨e1 ∪ e2,(measure_union_le _ _).trans (add_le_add b1 b2),?_⟩
  intro u out pre last suffix post final t g h otp len runs d1 d2 v good bad receipt
  apply h1 u (fun h => out (Or.inl h)) pre last suffix post final t g h otp len runs d1 d2 bad
  obtain ⟨a,p,gap,p',suf,p'',z,y,k,w,la,lb,da,db,dc,ready,nz,bound,checked,hm,i,entry⟩ := receipt
  have eq := (h2 u (fun h => out (Or.inr h)) a p gap p' suf p'' z y k w la lb da db dc ready
    nz bound (opened_checked checked)).2.1 i
  rw [entry,otp_value,hm] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.WhirAuxBatch
