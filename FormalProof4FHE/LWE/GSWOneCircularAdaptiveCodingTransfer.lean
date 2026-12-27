import FormalProof4FHE.LWE.GSWOneCircularExactMomentAdaptive
import FormalProof4FHE.LWE.GSWOneCircularProjectionSizeSecurity
import FormalProof4FHE.LWE.GSWOneCircularOperationalSecurity

/-! # Transferring adaptive access through a reversible encoding -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCoding
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open NativeDisclosure (Families Bounded Safe Paid safe_of_paid restored)
open NativeWindow (Shared Clean Wide prepare sample sample_size wide)
open NativeMoment (Readable Trees)
open ProjectionSize (Accurate Enough covers)

/-! ## A projection criterion for reading the original orientation bits -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "channel" => Bits (dimension k) → Bits (dimension k)
local notation "Poly" => Polynomial ℕ

noncomputable def response (F : Family) (Y : Obs) (s : Ks) :=
  Pr[= true | F s (save Y)].toReal

def FixedOrIdentity (u : channel) := u = id ∨ ∃ s, u = fun _ ↦ s

/-- Use only families of normalized observations with the same low mask
digits and response words. The fixed offset b can be chosen separately. -/
def Ready (h : ℕ) (F : Family) :=
  ∀ (Y : (Tmat) → Obs), (∀ T, Clean k (Y T)) →
    (∀ T, Shared k allBits (Y T) (Y 0)) →
    ∀ (b : Ks) (u : channel), FixedOrIdentity k u →
    NativeRows.Pass h k (fun T s ↦ response k F (Y T) (Parity.combine (u s) b))

theorem accurate (hk : scaleOK) (hw : Wide k) {h : ℕ} {F : Family}
    (hf : Ready k d h F) (b : Ks) (u : channel) (hu : FixedOrIdentity k u) :
    Accurate k d hk h (sample k b u F) Half := by
  intro c x e
  apply ProjectionSize.compare k _ (ProjectionSize.representative k d h)
  intro z
  let Y (T : Tmat) := prepare k b (ProjectionSize.simulate k d hk c x T e z)
  have hc (T : Tmat) : Clean k (Y T) := NativeOrientation.select_normal k _
  have hs (T : Tmat) : Shared k allBits (Y T) (Y 0) :=
    NativeWindow.prepare_shared k hw _ _ _ (ProjectionSize.shared k d hk c x T 0 e z) b
  convert hf Y hc hs b u hu using 1
  funext T s
  simp only [ProjectionSize.payoff,NativeBias.pay,sample,NativeWindow.post_score]
  rfl

theorem family (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : Families) (hf : Bounded P F)
    (h : ∀ᶠ i in atTop, ∃ r, Enough i r ∧ Ready i d r (F i)) : Safe F := by
  obtain ⟨ε,he,ht⟩ := ProjectionSize.bounded d hd hl (NativeOrientation.charge + P)
  apply safe_of_paid _ he
  filter_upwards [h,wide,ht] with i hi hw hb
  obtain ⟨r,hen,hp⟩ := hi
  have hit (u) (hu : FixedOrIdentity i u) : Paid i u (F i) (ε i) := by
    intro b
    have hg := hb r hen (sample i b u (F i)) (sample_size i b u (F i) P (hf i))
      (fun hk ↦ accurate i d hk hw hp b u hu)
      (fun hk s ↦ accurate i d hk hw hp b (fun _ ↦ u s) (.inr ⟨_,rfl⟩))
    simp only [NativeProtocol.gap,NativeProtocol.difference,NativeWindow.observe_zero] at hg
    exact hg
  exact ⟨hit _ (.inl rfl),hit _ (.inr ⟨_,rfl⟩)⟩

theorem original (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ r, Enough i r ∧ Ready i d r (restored i (F i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (F i))) := by
  have he := family d hd hl (NativeFlip.cost P) (fun i ↦ restored i (F i))
    (fun i ↦ NativeDisclosure.restored_size i P (F i) (hf i)) h
  simpa only [Safe,NativeDisclosure.restored_eq] using he

end

/-! ## Choosing a reversible encoding after observing the normalized key -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "channel" => Bits (dimension k) → Bits (dimension k)
local notation "size" => ProjectionSize.length d k

/-- The menu is fixed at each value of the shared data. Each normalized
view can select a different encoding and adaptive decision tree. -/
def Menu (spare bits : ℕ) (F : Family) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I) (encode : I → Equiv.Perm (Ks)),
    Fintype.card I ≤ 2^bits ∧ ∀ Y, Clean k Y → Shared k allBits Y X →
      ∃ i, Readable spare (response k F Y ∘ (encode i).symm)

theorem fix_response {n u : ℕ} {J : Bits n → ℝ} (h : Readable u J) (x : Bits n) :
    Readable u (fun _ : Bits n ↦ J x) := by
  obtain ⟨I,hI,p,f,hp,hs,hb,hl,he⟩ := h
  refine ⟨I,hI,p,fun i _ ↦ f i x,hp,hs,fun i _ ↦ hb i x,?_,fun _ ↦ he x⟩
  intro i
  obtain ⟨L,_⟩ := hl i
  exact ⟨fun _ ↦ L x,fun _ _ _ ↦ ⟨rfl,rfl⟩⟩

theorem pull {bits spare : ℕ} {F : Family} (hf : Menu k spare bits F)
    (Y : (Tmat) → Obs) (hc : ∀ T, Clean k (Y T))
    (hs : ∀ T, Shared k allBits (Y T) (Y 0))
    (b : Ks) (u : channel) (hu : FixedOrIdentity k u) :
    ∃ (I : Type) (_ : Fintype I) (D : I → Equiv.Perm (Ks)),
      Fintype.card I ≤ 2^bits ∧ ∀ T, ∃ i,
      Readable spare (fun x ↦ response k F (Y T) (Parity.combine (u (D i x)) b)) := by
  obtain ⟨I,hI,C,hcI,he⟩ := hf (Y 0) (hc _)
  refine ⟨I,hI,fun i ↦ (C i).symm.trans (Parity.flipBy b),hcI,fun T ↦ ?_⟩
  obtain ⟨i,hi⟩ := he _ (hc T) (hs T)
  refine ⟨i,?_⟩
  rcases hu with rfl|⟨s,rfl⟩
  · convert hi using 1
    funext x
    change response _ _ _ (Parity.combine (Parity.combine b _) b) = response k F (Y T) ((C i).symm x)
    congr 1
    funext j
    cases hb : b j <;> simp [Parity.combine,hb]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    fix_response hi (C i (Parity.combine s b))

theorem ready {bits spare a t : ℕ} {F : Family} (hf : Menu k spare bits F)
    (ha : 0 < a) (hn : 6*N ≤ 2^a*spare)
    (hb : bits + 2^(2*t)*(2*size+k) ≤ spare)
    (ht : 0 < t) (hr : (16*2^(a+10))^2 ≤ 2^(2*t)) :
    Ready k d (2*t) F := by
  intro Y hc hs b u hu
  obtain ⟨I,hI,D,hcI,he⟩ := pull k d hf Y hc hs b u hu
  exact ExactMoment.room ha hn hcI hb ht hr (covers k d _) (ProjectionSize.card k d)
    D _ he

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCoding
