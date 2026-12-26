import FormalProof4FHE.LWE.GSWOneCircularSecretCubeSecurity

/-! # Order information determined by fixed mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (Chart rotated move reorder act localGap fill build test Ready penalty)

/-! ## Keeping the leading pair of each group independent of the input mask -/

section

variable {n m u q w : ℕ}
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Tickets" => Bits u
local notation "Block" => Matrix (Fin u) (Fin m) (ZMod q)
local notation "gateSet" => batch q u m w
variable {l : ℕ}
variable (P : Fin u × Fin (l+1) × Bool ↪ Fin n)

def tail : Fin u × Fin l × Bool ↪ Fin n where
  toFun a := P (a.1,a.2.1.succ,a.2.2)
  inj' := by
    rintro ⟨a,j,b⟩ ⟨a',j',b'⟩ h
    simpa using P.injective h

theorem nested (a : Fin n) (ha : a ∈ Set.range (tail P)) (x : Tickets) :
    move (tail P) x a = move P x a := by
  obtain ⟨⟨i,j,b⟩,rfl⟩ := ha
  rw [SecretCube.move_at]
  exact (SecretCube.move_at P x i j.succ b).symm

theorem anchor (s : K) (hs : Ready (tail P) s) (v : Body) :
    ∃ C : Chart n m u q, C.key = rotated P s ∧ C.shift = (fun _ ↦ v) ∧
      ∀ i, C.slots i ∈ Set.range (tail P) := by
  obtain ⟨e,he⟩ := SecretCube.witness (tail P) s hs
  have hh (i : Fin u) : e i ∈ Set.range (tail P) := by
    by_contra hn
    have h (b : Bool) : s (e i) = b := by
      simpa only [SecretCube.rotated,Function.comp_apply,SecretCube.move_out _ _ _ hn]
        using he (fun _ ↦ b) i
    exact Bool.false_ne_true ((h false).symm.trans (h true))
  have hr (x : Tickets) (i : Fin u) : rotated P s x (e i) = x i := by
    simpa only [SecretCube.rotated,Function.comp_apply,nested P _ (hh i)] using he x i
  refine ⟨⟨rotated P s,fun _ ↦ v,e,hr,fun A ↦ SecretCube.slope P s * A,
    fun A ↦ binaryEmbed s ᵥ* A + v,?_⟩,rfl,rfl,hh⟩
  intro A x
  rw [SecretCube.linear P s x,add_vecMul,vecMul_vecMul,add_right_comm]

theorem front (C : Chart n m u q) (h : ∀ i, C.slots i ∈ Set.range (tail P))
    (A : Mask) (T : Block) (a : Fin u) (t : Bool) (j : Fin m) :
    fill C A T (P (a,0,t)) j = A (P (a,0,t)) j := by
  have hh (i : Fin u) : P (a,0,t) ≠ C.slots i := by
    obtain ⟨⟨r,b,d⟩,hi⟩ := h i
    rw [← hi]
    exact P.injective.ne (fun he ↦ Fin.succ_ne_zero b (Prod.mk.inj (Prod.mk.inj he.symm).2).1)
  rw [fill,Matrix.add_apply,SecretCube.outside _ _ _ hh,add_zero]

theorem build_size (hq : q = 2^w) (C : Chart n m u q) (A : Mask) (x : Tickets) :
    BatchSize gateSet w (reorder P x ∘ build C A) (adder w) := by
  have h := SecretCube.build_size hq C A
  exact ⟨fun i j ↦ h.mask (move P x i) j,h.body⟩

end

/-! ## A finite label on the order bits and the visible masks -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Mask" => PlantedMasks.Mask k
local notation "Tickets" => Bits u
local notation "SmallBatch" => BatchTranscript (ZMod (modulus k)) u (count k)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Patch" => Chart (dimension k) (count k) u (modulus k)

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
open SecretCube (release tags piece)
local notation "select" X:arg Y:arg => Affine.Digits.Splice.select k (active k) X Y

def column := NativeOrientation.pivot k (EntrySwap.left k)

theorem is_control : Control k (column k) := by
  intro i h
  have hh := congrArg Fin.val h
  simp only [column,NativeOrientation.pivot,publicColumn,Fin.val_natAdd,Fin.val_castAdd] at hh
  omega

noncomputable def markAt (A : Mask) (i : Fin u) (b : Bool) :=
  (A (L (i,0,b)) (column k)).val

noncomputable def order (X : Obs) : Tickets :=
  fun i ↦ if markAt k L X.1 i false = markAt k L X.1 i true then tags k L X i
    else decide (markAt k L X.1 i false < markAt k L X.1 i true)

noncomputable def visible (X : Obs) : Obs :=
  (fun i j ↦ if Control k j ∧ i ∈ Set.range (tail L) then 0 else X.1 i j,
    fun j ↦ if Control k j then 0 else X.2 j)

def Reads (b : ℕ) (D : offer) :=
  ∃ H : Obs → (Tickets) → Fin b, ∀ X Y, release k L X = release k L Y →
    H (visible k L X) (order k L X) = H (visible k L Y) (order k L Y) →
    accept (rawTest D) X = accept (rawTest D) Y

def Clear (A : Mask) := ∀ i, markAt k L A i false ≠ markAt k L A i true

theorem mark_act (X : Obs) (x : Tickets) (i : Fin u) (t : Bool) :
    markAt k L (act k L x X).1 i t = markAt k L X.1 i (t ^^ x i) := by
  simp only [markAt,SecretCube.act,ite_eq_left (is_control k),SecretCube.move_at]

theorem visible_act (X : Obs) (x : Tickets) :
    visible k L (act k L x X) = act k L x (visible k L X) := by
  have hi (i : Fin N) (y : Tickets) (h : i ∈ Set.range (tail L)) :
      move L y i ∈ Set.range (tail L) := by
    rw [← nested L _ h]
    obtain ⟨⟨a,b,t⟩,rfl⟩ := h
    rw [SecretCube.move_at]
    exact Set.mem_range_self _
  have he (i : Fin N) : move L x i ∈ Set.range (tail L) ↔ i ∈ Set.range (tail L) := by
    refine ⟨fun h ↦ ?_,hi i x⟩
    simpa only [SecretCube.involutive L x i] using hi _ x h
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  by_cases hj : Control k j <;> simp only [visible,SecretCube.act,hj,he,ite_true,ite_false]

theorem known (C : Patch) (h : ∀ i, C.slots i ∈ Set.range (tail L))
    (A : Mask) (Z : SmallBatch) (Y : Obs) :
    visible k L (select (build C A Z) Y) = visible k L (select (A,0) Y) := by
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    by_cases hj : Control k j
    · by_cases hi : i ∈ Set.range (tail L)
      · simp only [visible,ite_eq_left (And.intro hj hi)]
      have hh (a) : i ≠ C.slots a := fun he ↦ hi (he.symm ▸ h a)
      simp [visible,Affine.Digits.Splice.select,active,hj,build,fill,SecretCube.outside _ _ _ hh]
    simp [visible,Affine.Digits.Splice.select,active,hj]
  funext j
  by_cases hj : Control k j <;> simp [visible,hj,Affine.Digits.Splice.select,active]

theorem read_mark (C : Patch) (h : ∀ i, C.slots i ∈ Set.range (tail L))
    (A : Mask) (Z : SmallBatch) (Y : Obs) (a : Fin u) (t : Bool) :
    markAt k L (select (build C A Z) Y).1 a t = markAt k L A a t := by
  simp [markAt,Affine.Digits.Splice.select,active,is_control,build,front L C h]

theorem flex (C : Patch) (h : ∀ i, C.slots i ∈ Set.range (tail L))
    (A : Mask) (ha : Clear k L A) (Z : SmallBatch) (Y : Obs) (x : Tickets) :
    order k L (act k L x (select (build C A Z) Y)) =
      fun i ↦ decide (markAt k L A i (false ^^ x i) < markAt k L A i (true ^^ x i)) := by
  funext i
  simp only [order,mark_act,read_mark k L C h]
  have hh : markAt k L A i (false ^^ x i) ≠ markAt k L A i (true ^^ x i) := by
    cases x i
    · exact ha i
    exact Ne.symm (ha i)
  rw [ite_eq_right hh]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
