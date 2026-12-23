import FormalProof4FHE.LWE.GSWOneCircularStoredParityHighStep

/-! # Moving a control-body increment to a fixed ordinary public row -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Swap
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWQuadraticPreimageGSW
open IntervalCover.Circuit.Gates.Decode (unpack)
open scoped Classical

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Y" => Body k
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

def first : Fin M :=
  Fin.castAdd (columns (native k) N) (⟨0,by unfold publicSamples; omega⟩ : Fin (publicSamples k))

theorem public_zero (s : Secret k) : Q s (first k) = 0 := by
  exact GSWMixedRandomization.jointSignal_public (TFHE.Gadget.Base.gadget (native k))
    (binaryEmbed s) (⟨0,by unfold publicSamples; omega⟩ : Fin (publicSamples k))

structure Label (j : ℕ) where
  u : Fin (dimension j)
  v : Fin (dimension j)
  amplitude : ZMod (modulus j)

def tag (l : Label k) (s : Secret k) := s l.u && s l.v

def level (l : Label k) (b : Bool) : R := if b then l.amplitude else 0

theorem label (i : Fin M) : ∃ l : Label k, ∀ s : Secret k, Q s i = level k l (tag k l s) := by
  unfold count errorCount at i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · let t : Fin N := ⟨0,by have := dimension_ge k; omega⟩
    refine ⟨⟨t,t,0⟩,fun s ↦ ?_⟩
    simp only [level,ite_self]
    exact GSWMixedRandomization.jointSignal_public (TFHE.Gadget.Base.gadget (native k)) (binaryEmbed s) j
  · let u := encryptedIndex (native k) j
    let L := fullLayout (native k) N
    have he (s : Secret k) : Q s (Fin.natAdd (publicSamples k) j) =
        phaseMessage L (binaryEmbed s) (selfKeyMessages (native k).levels (binaryEmbed s)) j := by
      exact GSWMixedRandomization.jointSignal_control (publicSamples := publicSamples k)
        (TFHE.Gadget.Base.gadget (native k)) (binaryEmbed s) j
    cases hj : L.coordinate j with
    | none =>
      refine ⟨⟨u,u,L.weight j⟩,fun s ↦ ?_⟩
      rw [he,phaseMessage,hj]
      change (if s u then (1:R) else 0) * L.weight j = _
      cases hu : s u <;> simp [level,tag,hu]
    | some v =>
      refine ⟨⟨u,v,-L.weight j⟩,fun s ↦ ?_⟩
      rw [he,phaseMessage,hj]
      change -((if s v then (1:R) else 0) * ((if s u then 1 else 0) * L.weight j)) = _
      cases hu : s u <;> cases hv : s v <;> simp [level,tag,hu,hv]

variable (i : Fin (count k))

def perm := Equiv.swap (first k) i
def vec (b : Y) := b ∘ perm k i
def mat (A : AType) : AType := Matrix.of fun j ↦ vec k i (A j)

theorem vec_inv : Function.Involutive (vec k i) := by
  intro b
  funext j
  simp [vec,perm]

theorem mat_inv : Function.Involutive (mat k i) := by
  intro A
  ext j t
  exact congrFun (vec_inv k i (A j)) t

theorem noise_inv (G : Y → ℝ) :
    expectation (ProbComp.sampleIID M (fresh k)) G =
      expectation (ProbComp.sampleIID M (fresh k)) (fun e ↦ G (vec k i e)) := by
  unfold expectation
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ (vec_inv k i).bijective) _ _ fun e ↦ ?_
  simp only [Equiv.ofBijective_apply,ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn]
  congr 2
  exact Fintype.prod_equiv (perm k i).symm _ _ fun j ↦ by simp [vec]

theorem mask_inv (G : AType → ℝ) :
    expectation ($ᵗ AType) G = expectation ($ᵗ AType) (fun A ↦ G (mat k i A)) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.ofBijective _ (mat_inv k i).bijective) _ _ (fun _ ↦ rfl)

def pack (s : Secret k) (A : AType) (e : Y) (z : Y) : View k :=
  storeTranscript (native k) (A,binaryEmbed s ᵥ* A + e + (Q s + z))

def route (w : R) (v : View k) : View k :=
  let x := unpack (native k) (publicSamples k) v
  storeTranscript (native k) (mat k i x.1, vec k i x.2 + (Pi.single i w - Pi.single (first k) w))

theorem amend (s : Secret k) (w : R) (hw : Q s i = w) :
    vec k i (Q s) + (Pi.single i w - Pi.single (first k) w) = Q s := by
  subst w
  funext j
  by_cases hj : j = first k
  · subst j
    by_cases hi : first k = i
    · subst i; simp [vec,perm]
    simp [vec,perm,hi,public_zero]
  by_cases hi : j = i
  · subst j
    simp [vec,perm,hj,public_zero]
  simp [vec,perm,Equiv.swap_apply_of_ne_of_ne hj hi,Ne.symm hi,Ne.symm hj]

theorem move (s : Secret k) (A : AType) (e : Y) (w a : R) (hw : Q s i = w) :
    route k i w (pack k s (mat k i A) (vec k i e) (Pi.single (first k) a)) =
      pack k s A e (Pi.single i a) := by
  have ha (x y : Y) : vec k i (x + y) = vec k i x + vec k i y := rfl
  have hm : vec k i (binaryEmbed s ᵥ* mat k i A) = binaryEmbed s ᵥ* A := by
    funext j
    simp [vec,mat,vecMul,dotProduct,perm]
  have hv : vec k i (Pi.single (first k) a) = Pi.single i a := by
    funext j
    have he : perm k i j = first k ↔ j = i := by
      rw [← (perm k i).injective.eq_iff]
      simp [perm]
    simp [vec,Pi.single_apply,he]
  simp only [route,pack,unpack,readView_storeTranscript,mat_inv k i A,ha,hm,vec_inv k i e,hv]
  rw [add_assoc,add_right_comm (vec k i (Q s)),amend k i s w hw]

def fallback : Secret k := fun _ ↦ false

def filterGuess (l : Label k) (b : Bool) (s : Secret k) :=
  if tag k l s = b then s else fallback k

def candidate (l : Label k) (b : Bool) : Guess k :=
  fun v ↦ filterGuess k l b (f (route k i (level k l b) v))

noncomputable def hit (s t : Secret k) : ℝ := if t = s then 1 else 0

noncomputable def point (s : Secret k) (A : AType) (e : Y) (z : Y) :=
  hit k s (f (pack k s A e z))

theorem charge (l : Label k) (hl : ∀ s, Q s i = level k l (tag k l s))
    (s : Secret k) (A : AType) (e : Y) (a : R) (b : Bool) :
    let p := if tag k l s = b then point k f s A e (Pi.single i a) else 0
    let q := point k (candidate k f i l b) s (mat k i A) (vec k i e) (Pi.single (first k) a)
    p ≤ q ∧ q ≤ p + hit k s (fallback k) := by
  dsimp only [point,candidate]
  by_cases h : tag k l s = b
  · rw [ite_eq_left h,move k i _ _ _ _ _ ((hl s).trans (congrArg _ h))]
    generalize f _ = t
    unfold filterGuess
    split
    · simp [hit]; split <;> norm_num
    rename_i ht
    have hn : t ≠ s := by rintro rfl; contradiction
    simp [hit,hn]
    split <;> norm_num
  rw [ite_eq_right h]
  generalize f _ = t
  unfold filterGuess
  split
  · rename_i ht
    have hn : t ≠ s := by rintro rfl; contradiction
    simp [hit,hn]; split <;> norm_num
  simp [hit]; split <;> norm_num

abbrev Trial (j : ℕ) := Secret j →
  Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (modulus j)) → Body j → ℝ

noncomputable def avg (g : Trial k) :=
  expectation ($ᵗ Secret k) fun s ↦
    expectation ($ᵗ AType) fun A ↦
      expectation (ProbComp.sampleIID M (fresh k)) (g s A)

theorem linear (g h : Trial k) :
    avg k (fun s A e ↦ g s A e + h s A e) = avg k g + avg k h := by
  simp only [avg,expectation_add]

theorem mono {g h : Trial k} (hh : ∀ s A e, g s A e ≤ h s A e) :
    avg k g ≤ avg k h :=
  Span.mono_E _ fun s ↦ Span.mono_E _ fun A ↦ Span.mono_E _ (hh s A)

theorem rare : avg k (fun s _ _ ↦ hit k s (fallback k)) = (1/2:ℝ)^N := by
  simp only [avg,expectation_const,SquaredBias.expectation_uniform_eq_sum_div,hit]
  simp [Secret,Bits,one_div]

theorem actual_avg (z : Y) :
    payoff k f z = avg k (fun s A e ↦ point k f s A e z) := by
  simp only [payoff,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  simp only [avg,reward,actual,Prod.mk_add_mk,add_zero,point,hit,pack]
  rfl

noncomputable def moved (l : Label k) (a : R) (b : Bool) : Trial k :=
  fun s A e ↦ point k (candidate k f i l b) s (mat k i A) (vec k i e) (Pi.single (first k) a)

theorem moved_avg (l : Label k) (a : R) (b : Bool) :
    avg k (moved k f i l a b) = payoff k (candidate k f i l b) (Pi.single (first k) a) := by
  rw [actual_avg]
  unfold avg
  apply congrArg (expectation _)
  funext s
  conv_rhs => rw [mask_inv k i]
  apply congrArg (expectation _)
  funext A
  exact (noise_inv k i (fun e ↦ point k (candidate k f i l b) s (mat k i A) e
    (Pi.single (first k) a))).symm

noncomputable def both (l : Label k) (a : R) :=
  payoff k (candidate k f i l false) (Pi.single (first k) a) +
    payoff k (candidate k f i l true) (Pi.single (first k) a)

theorem sandwich (l : Label k) (hl : ∀ s, Q s i = level k l (tag k l s)) (a : R) :
    payoff k f (Pi.single i a) ≤ both k f i l a ∧
    both k f i l a ≤ payoff k f (Pi.single i a) + ((1/2:ℝ)^N + (1/2:ℝ)^N) := by
  rw [actual_avg,both,← moved_avg,← moved_avg,← linear,← rare,← linear,← linear]
  constructor
  · apply mono
    intro s A e
    have h := (charge k f i l hl s A e a false).1
    have g := (charge k f i l hl s A e a true).1
    unfold moved
    cases he : tag k l s <;> simp [he] at h g <;> linarith
  · apply mono
    intro s A e
    have h := (charge k f i l hl s A e a false).2
    have g := (charge k f i l hl s A e a true).2
    unfold moved
    cases he : tag k l s <;> simp [he] at h g <;> linarith

noncomputable def delta (a : R) := wins k f - payoff k f (Pi.single (first k) a)

theorem transfer (l : Label k) (hl : ∀ s, Q s i = level k l (tag k l s)) (a : R) :
    Step.drop k f (Pi.single i a) ≤
      delta k (candidate k f i l false) a + delta k (candidate k f i l true) a +
        ((1/2:ℝ)^N + (1/2:ℝ)^N) := by
  have h := (sandwich k f i l hl 0).1
  have g := (sandwich k f i l hl a).2
  simp only [both,Pi.single_zero,origin] at h g
  unfold Step.drop delta
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Swap
