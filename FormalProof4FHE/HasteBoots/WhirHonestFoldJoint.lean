module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldRows
public import FormalProof4FHE.HasteBoots.WhirHonestFoldDeep

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldJoint
open WhirGoldFour (K)
open WhirBooleanRows WhirRowClaims WhirSharedMachine WhirClassicalRounds
open WhirGamma WhirAgreement WhirParameters WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open WhirLiftBatch (Row allowance inner)
open WhirPulled (lift)
open InputIndexedOracle MeasureTheory Polynomial Finset
open scoped Classical
noncomputable section
variable {d b j n m k : ℕ} {agr : ℚ}


open WhirAdaptiveMemory
open NativeNTTRoots (goldilocksTop goldilocksTop_half)
open WhirJointBatch (main Joint)
open WhirOtp (Memory)

open WhirAdaptiveJoint (budget)
open WhirHonestFoldReader (Reader Known)

variable {S R Y : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (r : Reader profile Y) (L : Y → ℕ) (q : ℕ) (ctx : Digest) (index : ℕ) {sz : ℕ} (cfg : WhirOodBinding.Config 15 2 13 106 sz)

def Sound (d j b A : ℕ) (xs : Word (2^b)) (m : ℕ)
    (w : Y → Input → ℕ → K) (alpha : Y → Input → Fin 2 → K)
    (init : Y → Input → Memory → Row (2^b)) (rows : Y → Input → ℕ → Memory → Row (2^b)) :=
  ∃ exc : Set World, law exc ≤ budget q b ∧
    ∀ u ∉ exc, ∀ x (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
      pre.length = L x → Known r u pre x →
      chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
      completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
      completed profile secondTag post final h (shared u) (history step q start u).2 →
      ∀ mem, Available step start q profile ctx index cfg u pre mem →
      let v := fun i : Fin m => rows x pre i.val mem
      inner d j A xs (w x pre) (alpha x pre) (init x pre mem + mix v t) g h →
        Joint d j A xs (w x pre) (alpha x pre) (init x pre mem) v

theorem sound (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Y → Input → ℕ → K) (alpha : Y → Input → Fin 2 → K)
    (init : Y → Input → Memory → Row (2^b)) (rows : Y → Input → ℕ → Memory → Row (2^b)) :
    Sound step start profile r L q ctx index cfg d j b c.A (WhirDomain.points b root shift) m w alpha init rows := by
  let xs := WhirDomain.points b root shift
  have dist : Function.Injective xs := WhirDomain.checked (by omega) pos half
  let list := fun (_ : Y) (_ : Input) (v : Row (2^b)) =>
    WhirCandidateLedger.fromCertificate (a := b) (β := 0) c limit bits xs v.1 dist
  let base := fun (x : Y) (key : Input) (v : Row (2^b)) (p : K[X]) =>
    weight d (w x (key.take (L x))) p - v.2.1
  let deepGap := fun (i : Fin 2) (x : Y) (key : Input) (v : Row (2^b)) (p : K[X]) =>
    p.eval (alpha x (key.take (L x)) i) - v.2.2 i
  let T := fun x pre => measurements (weight d (w x pre)) (alpha x pre)
  obtain ⟨ex1,s1,ok1⟩ := WhirHonestFoldRows.bound step start q profile ctx index cfg r L rows init
    (fun x pre => checked xs (2^d+j-1) c.A (T x pre)) _ (fun x pre => line c xs dist ok (T x pre))
  obtain ⟨ex2,s2,ok2⟩ := WhirHonestFoldDeep.two step start q profile ctx index cfg r L m rows init
    list base (deepGap 0) (deepGap 1)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out x pre last suffix post final t g h len known runs d1 d2 mem avail v
  rintro ⟨p,tail,dp,dt,hit,sigma⟩
  let y := init x pre mem + mix v t
  let P := WhirMaskedTail.restore d p tail
  have deg : P.natDegree < 2^d+j := WhirMaskedTail.degree p tail dp dt
  rw [WhirMaskedTail.positions] at hit
  have size : c.A ≤ (matchesAt xs y.1 P).card := hit
  have listed : (list x (last ++ suffix) y).accepts P :=
    ⟨deg,_,size,fun _ hi => (mem_filter.mp hi).2⟩
  have old := (folded_eq profile multiLabel (L x) m (rows x) (init x) len runs suffix).1
  have gap : base x (last ++ suffix) y P + g*deepGap 0 x (last ++ suffix) y P +
      h*deepGap 1 x (last ++ suffix) y P = 0 := by
    simp only [base,deepGap,old]
    exact (WhirMaskedTail.sigma p tail dp _ _ _ _ _ _ _ _).mp sigma
  have together := ok2 u (fun x => out (Or.inr x)) x pre last suffix post final t g h len known runs d1 d2 mem avail P listed gap
  simp only [base,deepGap,old,sub_eq_zero] at together
  have certified : measurements (weight d (w x pre)) (alpha x pre) P = y.2 := by
    rw [measures]
    refine ⟨together.1,?_⟩
    intro i
    fin_cases i
    · exact together.2.1
    · exact together.2.2
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  have good := ok1 u (fun x => out (Or.inl x)) x m pre t mem len known avail
    (draws_of_chain profile multiLabel m runs)
  obtain ⟨a,r,da,ha,hr,_,same⟩ := WhirRowClaims.transfer xs dist hk (by omega)
    (T x pre) (init x pre mem) v t good P deg size certified
  refine ⟨_,size,?_⟩
  rintro row (rfl | ⟨i,rfl⟩)
  · exact ⟨a,da,ha,fun l hl => ((same l).mp hl).1⟩
  · exact ⟨r i,(hr i).1,(hr i).2,fun l hl => ((same l).mp hl).2 i⟩

theorem main_sound (m : ℕ) (w : Y → Input → ℕ → K) (alpha : Y → Input → Fin 2 → K)
    (init : Y → Input → Memory → Row (2^20)) (rows : Y → Input → ℕ → Memory → Row (2^20)) :
    Sound step start profile r L q ctx index cfg 18 228 20 main.cert.A main.xs m w alpha init rows :=
  sound step start profile r L q ctx index cfg (d := 18) (j := 228) (b := 20) (main14 (0 : Fin 4))
    (by decide) main.limit (WhirOrdinary.all_checked.2.1 (0 : Fin 4))
    goldilocksTop 12 (by decide) goldilocksTop_half m w alpha init rows

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldJoint
