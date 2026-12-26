import FormalProof4FHE.LWE.GSWOneCircularRowRequestsCausal

/-! # Security of adaptive requests given efficient simulation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowRequests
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

open SecretCube (act Ready)
open RowTransport (Preserves Quiet Covers short failure)
open WordSwap (unequal)
open NativeWord (ones)

/-! ## The reader and the two tests after reordering -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Swap" => Fin u × Fin 1 × Bool ↪ Fin (dimension k)

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

variable {t : ℕ}

local notation "Reader" => StoredParity.Circuit.View k → (Fin t ↪ Fin (dimension k))
local notation "cols" => RowSwap.active k
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "route" s:arg L:arg a:arg X:arg => schedule (RowSwap.active k) s L (a ∘ save) X

/-- The listener sees all responses, all public masks and the multiset
of full control rows. It requests distinct positions in sequence, and
reports disjoint pairs among the remaining positions. -/
structure Protocol (D : offer) (a : Reader) (U : Report) : Prop where
  causal : Causal cols (a ∘ save)
  free : ∀ X, Free (a (save X)) (U (save X))
  finish : ∀ X Y, Related cols X Y → Agree (a (save X)) t X Y →
    U (save X) = U (save Y) ∧ accept (rawTest D) X = accept (rawTest D) Y

def answer (D : offer) (U : Report) (s : Ks) (u : ℕ) (fault : Bool) : offer :=
  fun X ↦ if short k u (U X) s then pure fault else if fault then pure false else D X

noncomputable def view (a : Reader) (s : Ks) (L : Swap) (X : O) : O :=
  save (route s L a (readRaw X))

noncomputable def test (D : offer) (a : Reader) (U : Report) (s : Ks) (L : Swap)
    (fault : Bool) : offer := answer k D U s u fault ∘ view k a s L

theorem test_on (D : offer) (a : Reader) (U : Report) (s : Ks) (L : Swap)
    (b : Bool) (X : Obs) :
    accept (rawTest (test k D a U s L b)) X =
      accept (rawTest (answer k D U s u b)) (route s L a X) := by
  simp only [NativeParity.accept,liftObserver,test,view,Function.comp_apply,unpack,readView_storeTranscript]

theorem success (D : offer) (a : Reader) (U : Report) (h : Protocol k D a U)
    (s : Ks) (L : Swap) (hL : Paired s L) (X Y : Obs) (hr : Related cols X Y)
    (he : ∀ i ∉ Set.range L, X.1 i = Y.1 i)
    (hx : short k u (U (save (route s L a X))) s = false) :
    U (save (route s L a X)) = U (save (route s L a Y)) ∧
      accept (rawTest D) (route s L a X) = accept (rawTest D) (route s L a Y) := by
  have hp := (RowTransport.sufficient k u _ s).mp hx
  have hh := unchanged cols s L (a ∘ save) h.causal hL X Y hr he _
    (h.free _) hp
  exact h.finish _ _ hh.1 hh.2

end

/-! ## The two simulated tests ignore swaps on the paired rows -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "Tickets" => Bits u
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Swap" => Fin u × Fin 1 × Bool ↪ Fin (dimension k)

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

variable {t : ℕ}

local notation "Reader" => StoredParity.Circuit.View k → (Fin t ↪ Fin (dimension k))
local notation "cols" => RowSwap.active k
local notation "route" s:arg L:arg a:arg X:arg => schedule (RowSwap.active k) s L (a ∘ save) X

theorem accepted (D : offer) (U : Report) (s : Ks) (u : ℕ) (fault : Bool) (X : Obs) :
    accept (rawTest (answer k D U s u fault)) X =
      if short k u (U (save X)) s then (if fault then 1 else 0)
      else if fault then 0 else accept (rawTest D) X := by
  cases ht : short k u (U (save X)) s <;> cases fault <;>
    simp [NativeParity.accept,liftObserver,answer,ht]

theorem shifted (D : offer) (a : Reader) (U : Report) (h : Protocol k D a U)
    (s : Ks) (L : Swap) (hL : Paired s L) (x : Tickets) (X : Obs)
    (hx : short k u (U (save (route s L a X))) s = false) (fault : Bool) :
    accept (rawTest (test k D a U s L fault)) (act k L x X) =
      accept (rawTest (test k D a U s L fault)) X := by
  have hr : Related cols X (act k L x X) := by
    refine ⟨SecretCube.move L x,Prod.ext (Matrix.ext fun i j ↦ ?_) rfl⟩
    by_cases hj : Control k j <;> simp [act,turn,RowSwap.active,hj]
  have he : ∀ i ∉ Set.range L, X.1 i = (act k L x X).1 i := by
    intro i hi
    funext j
    simp [act,SecretCube.move_out L x i hi]
  obtain ⟨h₁,h₂⟩ := success k D a U h s L hL X _ hr he hx
  rw [test_on,test_on,accepted,accepted,h₁,h₂]

theorem quiet (D : offer) (a : Reader) (U : Report) (h : Protocol k D a U)
    (s : Ks) (L : Swap) (hL : Paired s L) (fault : Bool) :
    Quiet k u s (test k D a U s L fault) := by
  refine .inr ⟨L,ready s L hL,fun x X ↦ ?_⟩
  cases hx : short k u (U (save (route s L a X))) s
  · exact shifted k D a U h s L hL x X hx fault
  cases hy : short k u (U (save (route s L a (act k L x X)))) s
  · simpa only [SecretCube.undo] using
      (shifted k D a U h s L hL x _ hy fault).symm
  rw [test_on,test_on,accepted,accepted,hx,hy]
  simp

theorem between (D : offer) (X : Obs) :
    0 ≤ accept (rawTest D) X ∧ accept (rawTest D) X ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold NativeParity.accept
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem failure_on (U : Report) (s : Ks) (u : ℕ) (X : Obs) :
    accept (rawTest (failure k u U s)) X =
      if short k u (U (save X)) s then 1 else 0 := by
  cases ht : short k u (U (save X)) s <;>
    simp [NativeParity.accept,liftObserver,RowTransport.failure,ht]

def Efficient (u b : ℕ) (D : offer) (a : Reader) (U : Report) :=
  (∀ s, Mixture S (failure k u U s) b) ∧
    ∀ s (L : Fin u × Fin 1 × Bool ↪ Fin N), Paired s L →
      ∀ fault, Mixture S (test k D a U s L fault) b

theorem covers_paired (D : offer) (a : Reader) (U : Report)
    (h : Protocol k D a U) (he : Efficient k u b D a U)
    (s : Ks) (L : Swap) (hL : Paired s L) :
    Covers k u b s D (failure k u U s) := by
  refine ⟨schedule cols s L (a ∘ save),_,_,schedule_preserves cols s L _ h.causal,
    he.2 s L hL false,quiet k D a U h s L hL false,he.2 s L hL true,
    quiet k D a U h s L hL true,fun X ↦ ?_,fun X ↦ ?_,fun X ↦ ?_⟩
  · rw [test_on,accepted]
    cases short k u (U (save (route s L a X))) s <;>
      simp [(between k D (route s L a X)).1]
  · rw [test_on,test_on,accepted,accepted]
    cases short k u (U (save (route s L a X))) s <;>
      simp [(between k D (route s L a X)).2]
  rw [test_on,accepted,failure_on]
  simp

end

/-! ## Security of adaptive requests given efficient simulation -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Swap" => Fin u × Fin 1 × Bool ↪ Fin (dimension k)

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

variable {t : ℕ}

local notation "Reader" => StoredParity.Circuit.View k → (Fin t ↪ Fin (dimension k))

theorem covers_empty (D : offer) (a : Reader) (U : Report)
    (he : Efficient k u b D a U) (s : Ks)
    (hs : ¬∃ L : Swap, Paired s L) :
    Covers k u b s D (failure k u U s) := by
  have hf : ∀ X, accept (rawTest (failure k u U s)) X = 1 := by
    intro X
    rw [failure_on]
    cases ht : short k u (U (save X)) s
    · obtain ⟨L,hL,_⟩ := choose s _ ((RowTransport.sufficient k u _ s).mp ht)
      exact (hs ⟨L,hL⟩).elim
    rfl
  let E : offer := fun _ ↦ pure false
  have hz : ∀ X, accept (rawTest E) X = 0 := by
    intro X
    simp [NativeParity.accept,liftObserver,E]
  refine ⟨id,E,_,⟨Function.injective_id,fun _ ↦ rfl⟩,?_,.inl ⟨_,hz⟩,
    he.1 s,.inl ⟨_,hf⟩,fun X ↦ ?_,fun X ↦ ?_,fun X ↦ le_rfl⟩
  · refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _),?_⟩
    intro X
    simp [E]
  · rw [hz]
    exact (between k D X).1
  rw [hz,hf,zero_add]
  exact (between k D X).2

theorem reported (D : offer) (a : Reader) (U : Report)
    (h : Protocol k D a U) (he : Efficient k u b D a U) :
    RowTransport.Reported k u l b D := by
  refine ⟨U,he.1,fun s ↦ ?_⟩
  by_cases hs : ∃ L : Swap, Paired s L
  · obtain ⟨L,hL⟩ := hs
    exact covers_paired k D a U h he s L hL
  exact covers_empty k D a U he s hs

def Realized (u l b : ℕ) (D : offer) :=
  ∃ (t : ℕ) (a : O → (Fin t ↪ Fin N)) (U : O → (Fin l × Bool ↪ Fin N)),
    Protocol k D a U ∧ Efficient k u b D a U

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hc : ∀ᶠ i in atTop, Realized i (d (atRoot i)) (RowSwap.pairs i d) (P.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply RowTransport.reports d hd hl P D
  filter_upwards [hc] with i hi
  obtain ⟨_,a,U,h,he⟩ := hi
  exact reported i _ a U h he

end

end FormalProof4FHE.LWE.GSWOneCircular.RowRequests
