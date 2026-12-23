module
public import FormalProof4FHE.TFHE.PBSRenewHistory
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock)

def advance (v : Draw) (r : Fresh) (ct : Cipher) : Cipher :=
  evaluate t g (prepare t (withRing s (splitMasks v.1).2) v.2.1)
    (encrypt s (rightMask (r.2.1,r.1)) a r.2.2.1) ct

def delta (w : Word) := g.form.right * residual w b

theorem delta_bound (w : Word) (h : ¬ outsideAt Wide.lim w b) :
    |delta g b w| ≤ 204522252 := by
  have hw : distance w b ≤ 102261126 :=
    le_of_not_gt fun hn => h (Or.inr (Or.inr hn))
  have hr : |residual w b| ≤ 102261126 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hw
  unfold delta
  rw [abs_mul]
  exact mul_le_mul (show |g.form.right| ≤ 2 by cases g <;> decide) hr (abs_nonneg _) (by decide)

theorem advance_eq (ct : Cipher) (u : Joint) :
    readPhase s (advance t g a s u.2.1 (u.1,u.2.2) ct) =
    output t g a b (setupRear s u.1) (feedback (liftCipher ct))
      (delta g b (readPhase s ct)) false (inject u.2.1 u.2.2.1 u.2.2.2) := by
  unfold advance
  rw [← same t g s a u]
  conv_lhs => rw [← extract_lift ct]
  rw [second_eq t g a b,read_extract]
  have h := read_extract s (liftCipher ct)
  rw [extract_lift] at h
  rw [h]
  rfl

/-- A first failure at this gate costs at most this much, independently
of the length of the prior history. This is a joint event bound. -/
def rate : ℝ := 197*(15/2^54)

theorem renewal (hk : FitsKey joint s) (hg : g.form.right = g.form.left)
    (C : Draw → Cipher) :
    (law rows).real {u | ¬ outsideAt Wide.lim (readPhase s (C u.2.1)) b ∧
      outsideAt Wide.lim (readPhase s (advance t g a s u.2.1 (u.1,u.2.2) (C u.2.1)))
        (g.truth a b)} ≤ rate := by
  refine (measureReal_mono ?_).trans (adaptive t g a b s rows hk hg
    (fun v => feedback (liftCipher (C v))) (fun v => delta g b (readPhase s (C v))))
  rintro u ⟨hin,hout⟩
  refine ⟨delta_bound g b _ hin,?_⟩
  rw [advance_eq t g a b s, outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)] at hout
  simpa only [Wide.lim,Nat.cast_ofNat] using! hout

/-- The head is the outermost (last) gate. Its bit is the fresh left input. -/
structure Link where
  gate : Gate
  bit : Bool
  symmetric : gate.form.right = gate.form.left

def expected (initial : Bool) : List Link → Bool
  | [] => initial
  | l :: ls => l.gate.truth l.bit (expected initial ls)

variable (initial : Bool) (C : Draw → Cipher)
def chain : (ls : List Link) → History ls.length → Draw → Cipher
  | [], _, v => C v
  | l :: ls, h, v => advance t l.gate l.bit s v (h 0) (chain ls (Fin.tail h) v)

def lastBad (ls : List Link) (h : History ls.length) (v : Draw) :=
  outsideAt Wide.lim (readPhase s (chain t s C ls h v)) (expected initial ls)

def anyBad : (ls : List Link) → History ls.length → Draw → Prop
  | [], h, v => lastBad t s initial C [] h v
  | l :: ls, h, v => anyBad ls (Fin.tail h) v ∨ lastBad t s initial C (l :: ls) h v

theorem last_imp (ls : List Link) (h : History ls.length) (v : Draw) :
    lastBad t s initial C ls h v → anyBad t s initial C ls h v := by
  cases ls with
  | nil => exact id
  | cons l ls => rw [anyBad]; exact Or.inr

/-- The initial ciphertext can be chosen using the entire original draw.
Only the fresh left inputs are sampled independently at successive links. -/
theorem depth (hk : FitsKey joint s) {q : ℝ} (hq : 0 ≤ q)
    (base : (experiment rows).real {v | outsideAt Wide.lim (readPhase s (C v)) initial} ≤ q)
    (ls : List Link) :
    (pathLaw rows ls.length).real {w | anyBad t s initial C ls w.1 w.2} ≤
      q + ls.length * rate := by
  induction ls with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    apply average _ _ hq
    intro h
    exact base
  | cons l ls ih =>
    let A (w : History ls.length × Joint) := anyBad t s initial C ls w.1 w.2.2.1
    let B (w : History ls.length × Joint) :=
      ¬ lastBad t s initial C ls w.1 w.2.2.1 ∧
      outsideAt Wide.lim (readPhase s (advance t l.gate l.bit s w.2.2.1
        (w.2.1,w.2.2.2) (chain t s C ls w.1 w.2.2.1))) (expected initial (l::ls))
    let μ := (history rows ls.length).prod (law rows)
    have ha : μ.real {w | A w} ≤ q + ls.length * rate := by
      rw [(priorLaw rows ls.length).measureReal_eq
        (p := fun w => anyBad t s initial C ls w.1 w.2) ((Set.to_countable _).measurableSet)]
      exact ih
    have hb : μ.real {w | B w} ≤ rate := by
      apply average
      · norm_num [rate]
      intro h
      exact renewal t l.gate l.bit (expected initial ls) s rows hk l.symmetric (chain t s C ls h)
    have hu : μ.real {w | A w ∨ B w} ≤ q + (l::ls).length * rate :=
      (measureReal_union_le _ _).trans ((add_le_add ha hb).trans (by
        rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring)))
    rw [← (splitLaw rows ls.length).measureReal_eq (p := fun w => A w ∨ B w)
      ((Set.to_countable _).measurableSet)] at hu
    refine (measureReal_mono ?_).trans hu
    rintro ⟨h,v⟩ bad
    change anyBad t s initial C (l::ls) h v at bad
    rw [anyBad] at bad
    refine or_iff_not_imp_left.mpr fun hn => ⟨fun hx => hn (last_imp t s initial C ls _ _ hx),?_⟩
    have hh := bad.resolve_left hn
    unfold lastBad at hh
    rw [chain] at hh
    exact hh
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
