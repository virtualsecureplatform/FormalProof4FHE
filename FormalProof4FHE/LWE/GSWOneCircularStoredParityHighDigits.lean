import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashInterval
import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublic

/-! # Hiding only high digits on quadratic control columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Rigidity.Public (swap)
open Lossy.Interval (mask localBatch local_bound)
open scoped Classical

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "Y" => Body k

noncomputable def active (j : Fin M) := decide (∃ s : Secret k, cross k s j ≠ 0)

theorem inactive (s : Secret k) (j : Fin M) (h : active k j = false) :
    cross k s j = 0 := by
  by_contra he
  exact Bool.false_ne_true (h.symm.trans (decide_eq_true (show ∃ t, cross k t j ≠ 0 from ⟨s,he⟩)))

theorem public_untouched (j : Fin (publicSamples k)) :
    active k (Fin.castAdd (GSWQuadraticPreimageGSW.columns (native k) N) j) = false := by
  simp [active,cross,Layout.cross]

def shift (h : Fin M → Bool) (y : Y) : Y := mask (wideRadius k) M h y

noncomputable def rate (h : Fin M → Bool) (u : Secret k → Y) :=
  expectation (source k) fun x ↦ expectation ($ᵗ Y) fun y ↦
    reward k f x (applyShift k (genuine k) x.1 + (0,shift k h y + u x.1))

theorem start (F : ∀ j, Guess j) :
    rate k (F k) (fun _ ↦ false) (cross k) = wins k (F k) := by
  rw [diagonal F k]
  have h (y : Y) : shift k (fun _ ↦ false) y = 0 := by
    funext j
    simp [shift,mask]
  simp only [rate,h,zero_add,← split_signal,expectation_const]

def test (s : Secret k) (A : AType) (v : Y) : ProbComp Bool :=
  pure (decide (f (storeTranscript (native k)
    (A,binaryEmbed s ᵥ* A + v + (applyShift k (genuine k) s).2)) = s))

noncomputable def point (h : Fin M → Bool) (s : Secret k) (A : AType) (c : Y) :=
  Pr[= true | localBatch (wideRadius k) M (fresh k) h c >>= test k f s A].toReal

theorem rate_eq (h : Fin M → Bool) (u : Secret k → Y) :
    rate k f h u = expectation ($ᵗ Secret k) fun s ↦
      expectation ($ᵗ AType) fun A ↦ point k f h s A (u s) := by
  simp only [rate,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  apply congrArg (expectation _)
  funext A
  rw [point,PartialSearch.event]
  simp only [localBatch,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext y
  simp only [reward,applyShift,Prod.mk_add_mk,add_zero,shift,test,output,
    decide_eq_true_eq,add_left_comm,add_comm]

noncomputable def loss := Reduction.loss M (wideRadius k) (retries k) 1

theorem compare :
    rate k f (active k) (cross k) ≤ rate k f (active k) 0 + (loss k + loss k) := by
  let _ : NeZero (2 * wideRadius k) := ⟨by unfold wideRadius GSWOneCircular.weight radius; positivity⟩
  rw [rate_eq,rate_eq]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) (loss k + loss k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  conv_rhs => rhs; rw [← expectation_const ($ᵗ AType) (loss k + loss k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro A
  have hd := local_bound (wideRadius k) M (retries k) (active k) (cross k s) (inactive k s)
  have hu := (tvDist_bind_right_le (test k f s A) _ _).trans hd
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
    ((abs_probOutput_toReal_sub_le_tvDist _ _).trans hu))

theorem loss_negligible : negligible (fun j ↦ ENNReal.ofReal (loss j)) := by
  refine negligible_of_le ?_ native_overhead_negligible
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold loss overhead Reduction.loss count
  have h : 1 ≤ narrowPrecision j + GSWOneCircular.weight j :=
    Nat.succ_le_of_lt (by unfold GSWOneCircular.weight; positivity)
  gcongr

variable (F : ∀ j, Guess j) {B : Polynomial ℕ}

theorem affine_secure (hl : Hard dimension)
    (hf : ∀ j l, Builds (wires j) {fun x ↦ F j x l} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (rate j (F j) (active j) 0)) := by
  obtain ⟨ε,he,hu⟩ := uniform_affine F hl hf
  refine negligible_of_le ?_ he
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold rate
  rw [swap,← expectation_const ($ᵗ Body j) (ε j)]
  apply Span.mono_E
  intro y
  have h := hu j ((genuine j).1,shift j (active j) y)
  simpa only [response,applyShift,genuine,Pi.zero_apply,Prod.mk_add_mk,add_zero] using h

theorem endpoint (hl : Hard dimension)
    (hf : ∀ j l, Builds (wires j) {fun x ↦ F j x l} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (rate j (F j) (active j) (cross j))) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (affine_secure F hl hf)
    (negligible_ofReal_add loss_negligible loss_negligible))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (compare j _)

noncomputable def payoff (b : Y) :=
  expectation (source k) fun x ↦ reward k f x (actual k x + (0,b))

theorem origin : payoff k f 0 = wins k f := by
  let A : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k f
  have h := diagonal A k
  have hh : A k = f := Function.update_self _ _ _
  rw [hh] at h
  simpa only [payoff,Prod.mk_zero_zero,add_zero] using h.symm

theorem positive (b : Y) : 0 ≤ payoff k f b := by
  rw [← expectation_const (source k) (0:ℝ)]
  apply Span.mono_E
  intro x
  unfold reward
  split <;> norm_num

theorem translate_payoff (b c : Y) :
    payoff k (shifted k f (0,b)) c = payoff k f (b + c) := by
  unfold payoff
  apply congrArg (expectation _)
  funext x
  simp only [reward,shifted,IntervalCover.Circuit.Gates.Decode.unpack,GSWMixedStoredView.readView_storeTranscript,add_assoc,
    Prod.mk_add_mk,add_zero,add_comm c b]

theorem mean : rate k f (active k) (cross k) =
    expectation ($ᵗ Y) (fun y ↦ payoff k f (shift k (active k) y)) := by
  unfold rate
  rw [swap]
  apply congrArg (expectation _)
  funext y
  unfold payoff
  apply congrArg (expectation _)
  funext x
  rw [split_signal,add_assoc]
  simp only [Prod.mk_add_mk,add_zero,add_comm (cross k x.1)]

theorem reduced : ∃ y, payoff k f (shift k (active k) y) ≤ rate k f (active k) (cross k) := by
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ
    (fun y ↦ payoff k f (shift k (active k) y)) Finset.univ_nonempty
  refine ⟨y,?_⟩
  rw [mean,← expectation_const ($ᵗ Y) (payoff k f (shift k (active k) y))]
  exact Span.mono_E _ (fun z ↦ hy z (Finset.mem_univ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits
