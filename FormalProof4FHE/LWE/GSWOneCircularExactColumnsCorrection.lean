import FormalProof4FHE.LWE.GSWOneCircularScaledProductSecurity

/-! # Public corrections at selected ordinary responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactColumns
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open ScaledProduct (Feasible Short)

/-! ## Guessing the errors of a fixed number of adaptively chosen responses -/

section

variable {p d r c E : ℕ}
local notation "P" => ZMod p
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Tri" => BatchTranscript (ZMod p) d r
local notation "Body" => Fin r → ZMod p
local notation "Sel" => Fin c → Option (Fin r)
local notation "Hints" => Fin c → Option (Fin r) × Fin (2*E+1)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s

/-- Keep every ordinary mask and replace the responses at the specified
positions with their exact inner products. Omissions and repetitions are allowed. -/
def clean (a : Sel) (s : Bits d) (Y : Tri) : Tri :=
  (Y.1,fun j ↦ if ∃ i, a i = some j then ((bits s) ᵥ* Y.1) j else Y.2 j)

def code (x : P) (h : (mag x).natAbs ≤ E) : Fin (2*E+1) :=
  ⟨(mag x + E).toNat,by omega⟩

def decode (i : Fin (2*E+1)) : P := ((i.val : ℤ) - E : ℤ)

theorem decode_code (x : P) (h : (mag x).natAbs ≤ E) :
    decode (code x h) = x := by
  have he : (((code x h).val : ℤ) - E : ℤ) = mag x := by unfold code; dsimp; omega
  rw [decode,he,← LatticeCrypto.centeredRepr_intCast]

def label (a : Sel) (f : Body) (h : ∀ j, (mag (f j)).natAbs ≤ E) : Hints :=
  fun i ↦ (a i,match a i with
    | none => ⟨0,by omega⟩
    | some j => code (f j) (h j))

noncomputable def noise (z : Hints) (j : Fin r) : P :=
  if h : ∃ i, (z i).1 = some j then decode (z h.choose).2 else 0

theorem noise_label (a : Sel) (f : Body) (h : ∀ j, (mag (f j)).natAbs ≤ E) (j : Fin r) :
    noise (label a f h) j = if ∃ i, a i = some j then f j else 0 := by
  unfold noise
  split
  · rename_i ha
    have ht : a ha.choose = some j := ha.choose_spec
    rw [ite_eq_left (show ∃ i, a i = some j from ha)]
    have h₀ (i : Fin c) (h₀ : a i = some j) : decode (label a f h i).2 = f j := by
      simp [label,h₀,decode_code]
    exact h₀ _ ht
  · rename_i ha
    exact (ite_eq_right ha).symm

noncomputable def correct (z : Hints) (Y : Tri) : Tri :=
  (Y.1,fun j ↦ Y.2 j + (-noise z j))

theorem corrected (a : Sel) (s : Bits d) (Y : Tri) (f : Body)
    (h : ∀ j, (mag (f j)).natAbs ≤ E) (hy : Y.2 = (bits s) ᵥ* Y.1 + f) :
    correct (label a f h) Y = clean a s Y := by
  refine Prod.ext rfl ?_
  funext j
  simp only [correct,noise_label,clean,hy,Pi.add_apply]
  split <;> simp

variable {w : ℕ}
def work (d r w : ℕ) := (d+1)*r*w*adder w

theorem cost (hp : p = 2^w) (z : Hints) :
    Builds (batch p d r w) (pull (correct z) (batch p d r w)) (work d r w) := by
  refine bundle ⟨fun i j ↦ (input.mask i j).budget (Nat.zero_le _),?_⟩
  intro j
  change Has (batch p d r w) w (fun x ↦ x.2 j + (-noise z j)) (adder w)
  simpa only [zero_add] using plus hp
    ((input (n := d) (m := r) (w := w) (q := p)).body j)
    (constant (-noise z j))

end

/-! ## Polynomial cost of correcting the sample before computing the coefficients -/

section

variable {X Y : Type} {T : Signals Y} {S : Signals X} {a b p w : ℕ}

theorem pre {f : X → Y} (hf : Builds S (pull f T) a) {g : Y → ZMod p} (hg : Has T w g b) :
    Has S w (fun x ↦ g (f x)) (a+b) := by
  simpa only [Has,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,pull,
    ← Set.range_comp,Function.comp_def] using! hf.series (hg.subst f)

end

section

variable (m : DimFamily) (k : ℕ) {c : ℕ}
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Tr" => NativeTriangle.Table m k
local notation "coin" => Associated.Coins m k

local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "Bodies" => TableSeed.Errors m k

local notation "pairs" => Nat.choose (m.len k) 2

local notation "W" => width (atRoot k)
local notation "forms" => Fin (Nat.choose (m.len k) 2) →
  Fin (Nat.choose (m.len k) 2) × Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "B" => narrowPrecision (atRoot k)
local notation "d" => DimFamily.len m k

local notation "Sel" => Fin c → Option (Fin (Nat.choose (m.len k) 2))
local notation "Hints" => Fin c → Option (Fin (Nat.choose (m.len k) 2)) ×
  Fin (2*narrowPrecision (atRoot k)+1)

noncomputable def bill : Polynomial ℕ :=
  let w := (Polynomial.X+1)^2
  (size+1)*size^2*w*(w*(4*w+2))

noncomputable def options (c : ℕ) : Polynomial ℕ :=
  ((size^2+1)*(2*(Polynomial.X+1)^4+1))^c

theorem work_le (hk : idx ≤ k) : work d pairs W ≤ bill.eval k := by
  have hd := m.upper k
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd _)
  have hw : W ≤ (k+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  simp only [bill,work,adder,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq]
  gcongr

theorem number (hk : idx ≤ k) : Fintype.card (Hints) ≤ (options c).eval k := by
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left (m.upper k) _)
  have he : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 4
  simp only [options,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,Fintype.card_prod]
  gcongr

theorem feasible (hk : idx ≤ k) (z : Hints) {T L : ℕ} {U : Tr → Tr} {R : Tr → forms}
    (h : Feasible m k T L U R) :
    Feasible m k (bill.eval k + T) L (U ∘ correct z) (R ∘ correct z) := by
  have hf := (cost («d» := d) (show modulus idx = 2^W by unfold modulus; rfl) z).budget
    (work_le m k hk)
  exact ⟨⟨fun i j ↦ pre hf (h.1.mask i j),fun j ↦ pre hf (h.1.body j)⟩,
    fun i j ↦ pre hf (h.2.1 i j),fun _ ↦ h.2.2 _⟩

def advice (a : Sel) (r : coin) : Hints :=
  label a (Associated.fill idx pairs r.1) (fun _ ↦ Associated.bounded _ _)

theorem advice_runs (a : Sel) (s : Ks) (r : coin) :
    correct (advice m k a r) (low s r) = clean a s (low s r) := by
  refine corrected _ _ _ _ _ ?_
  simp [Associated.build,TableSeed.table,TableSeed.entry,encode,Recycle.batch]

def evaluate (U : Tr → Tr) (R : Tr → forms) (a : Sel) (s : Ks) (r : coin) : Bodies :=
  let Y := clean a s (low s r)
  ScaledProduct.value s (U Y) (R Y) (rows r.2)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactColumns
