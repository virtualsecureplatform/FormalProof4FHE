import FormalProof4FHE.LWE.GSWOneCircularChosenMessageEncryption

/-! # Compiling a chosen-message adversary on the stored GSW key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open DigitSlice (Observers Noises Secure)

open GSWGadget GSWAccumulator GSWMasking GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## A circuit interface for the two stages of the chosen-message experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

local notation "Tape" => Coins (publicSamples k) ((dimension k + 1) * width k)
local notation "Adv" => StoredAdversary (native k) (dimension k) (publicSamples k)

/-- The online calculation with the challenge coin fixed. It runs the
original first stage on the full public view and passes a single selected
ciphertext to the second stage. The latter learns neither the coin nor
the unused ciphertext from this interface. -/
def session (A : Adv) (b : Bool) (x : Input k) : ProbComp Bool := do
  let m ← A.chooseMessages x.1
  let guess ← A.distinguish m.2.2 (x.2 (if b then m.1 else m.2.1))
  pure (b == guess)

def sample (A : Adv) (v : view) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let c ← $ᵗ Tape
  session k A b (prepare k c v)

/-- Pre-sampling the public selector tape is sound even for a randomized
message choice depending on every public row and control. -/
theorem sample_law (A : Adv) (v : view) :
    evalDist (sample k A v) = evalDist (challenge g N pub A v) := by
  simp only [sample,session,challenge,game,maskingView,LawfulMonad.pure_bind,
    storeTable_tableOfPublicKey,encrypt,bind_map_left]
  refine evalDist_bind_congr' _ (fun b ↦ ?_)
  rw [evalDist_bind_bind_swap]
  simp only [prepare_eq]
  rfl

/-- Bound the adversary's work, allowing the two ciphertext inputs as
wires. The encryption circuit itself has a separate polynomial bound. -/
def Efficient (A : Adv) (b : ℕ) :=
  ∀ t, Mixture (inputs k) (session k A t) b

theorem challenge_size (A : Adv) {b : ℕ} (h : Efficient k A b) :
    Mixture (PublicCircuit.signals k (prepCost.eval k)) (challenge g N pub A) b := by
  have hc : Mixture (PublicCircuit.signals k (prepCost.eval k)) (sample k A) b := by
    refine IntervalCover.Circuit.Gates.Decode.random ($ᵗ Bool)
      (fun t v ↦ ($ᵗ Tape) >>= fun c ↦ session k A t (prepare k c v)) ?_
    intro t
    refine IntervalCover.Circuit.Gates.Decode.random ($ᵗ Tape)
      (fun c v ↦ session k A t (prepare k c v)) (fun c ↦ ?_)
    exact PublicCircuit.substitute (prepare k c) (h t) (access k c)
  obtain ⟨I,hi,p,f,hp,ht,hf,he⟩ := hc
  refine ⟨I,hi,p,f,hp,ht,hf,fun v ↦ ?_⟩
  rw [← he]
  exact congrArg ENNReal.toReal (probOutput_congr rfl (sample_law k A v).symm)

end

/-! ## Masking error for one fresh GSW encryption of a chosen bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k

local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Adv" => StoredAdversary (native k) (dimension k) (publicSamples k)

noncomputable def loss :=
  ((N+1) * W : ℕ) * (Real.sqrt ((modulus k : ℝ) ^ (N+1) / (2:ℝ)^pub) / 2)

theorem loss_le : loss k ≤ ((N+1) * W : ℕ) * (1/2:ℝ)^k := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : Real.sqrt ((modulus k : ℝ) ^ (N+1) / (2:ℝ)^pub) ≤ (1/2:ℝ)^k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hm : (modulus k : ℝ) ^ (N+1) * (2:ℝ) ^ (2*k) ≤ (2:ℝ)^pub := by
      exact_mod_cast masking_cardinality_margin k
    calc
      _ ≤ 1/(2:ℝ)^(2*k) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        simpa only [one_mul] using hm
      _ = _ := by rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  exact (half_le_self (Real.sqrt_nonneg _)).trans h

theorem loss_small : negligible (fun k ↦ ENNReal.ofReal (loss k)) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
      ((size+1)*(Polynomial.X+1)^2))
  intro i
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,size_eq,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (loss_le i)

/-- Winning bias in the generator and encryption experiment of GSWMasking. -/
noncomputable def bias (χ : ProbComp R) (A : Adv) :=
  |(Pr[= true | operationalGame g χ A]).toReal - 1 / 2|

theorem bound (χ : ProbComp R) (A : Adv) :
    bias k χ A ≤ advantage g N pub χ (challenge g N pub A) +
      LearningWithErrors.realAdvantage (binary N (count k) χ)
        (liftObserver g N pub (challenge g N pub A)) + loss k := by
  unfold loss
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact indCPA_le g N pub χ A

end

/-! ## Ordinary randomized circuits that receive one challenge ciphertext -/

section

variable (k : ℕ)
local notation "S" => StoredParity.Circuit.wires k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

local notation "W" => width k
local notation "rows" => Fin (dimension k + 1)
local notation "cols" => Fin ((dimension k + 1) * width k)
local notation "CT" => StoredCiphertext (native k) (dimension k + 1)
local notation "Adv" => StoredAdversary (native k) (dimension k) (publicSamples k)

abbrev Single := StoredParity.Circuit.View k × CT

def cipherBit (i : rows) (j : cols) (u : Fin W) (x : Single k) : Bool :=
  (word W (ciphertextView g x.2 i j)).getLsbD u.val

def offered : Signals (Single k) :=
  pull Prod.fst S ∪ {x | ∃ i j u, x = cipherBit k i j u}

def send (m : Bool) (x : Input k) : Single k := (x.1,x.2 m)

theorem branch (m : Bool) {b : ℕ} {D : Single k → Bool}
    (hd : Builds (offered k) {D} b) : Builds (inputs k) {D ∘ send k m} b := by
  have h : pull (send k m) (offered k) ⊆ inputs k := by
    rintro _ ⟨f,hf,rfl⟩
    rcases hf with ⟨v,hv,rfl⟩|⟨i,j,u,rfl⟩
    · exact Or.inl ⟨v,hv,rfl⟩
    exact Or.inr ⟨m,i,j,u,rfl⟩
  have hu := hd.subst (send k m)
  rw [show pull (send k m) {D} = {D ∘ send k m} from Set.image_singleton] at hu
  simpa only [zero_add] using (Builds.wires h).series hu

theorem select {a b : ℕ} {M : view → Bool} {D : Single k → Bool} (t : Bool)
    (hm : Builds S {M} a) (hd : Builds (offered k) {D} b) :
    Builds (inputs k) {fun x ↦ t == D (send k (M x.1) x)} ((a+b+1)+(a+b+1)+1) := by
  have hs : Builds (inputs k) {M ∘ Prod.fst} a := by
    have hu := hm.subst (Prod.fst : Input k → view)
    rw [show pull (Prod.fst : Input k → view) {M} = {M ∘ Prod.fst} from
      Set.image_singleton] at hu
    have hi : pull (Prod.fst : Input k → view) S ⊆ inputs k := Set.subset_union_left
    simpa only [zero_add] using (Builds.wires hi).series hu
  have hl := combine hs (branch k true hd) (· && ·)
  have hr := combine hs (branch k false hd) (fun m z ↦ !m && z)
  have he := combine hl hr (fun x y ↦ t == (x || y))
  have eq (x : Input k) :
      (t == D (send k (M x.1) x)) =
      (t == ((M x.1 && D (send k true x)) || (!M x.1 && D (send k false x)))) := by
    cases h : M x.1 <;> simp
  simp_rw [eq]
  exact he

variable {I : Type} [Fintype I]

/-- A finite random tape shared between message choice and decision.
The decision receives the full stored view and one challenge ciphertext. -/
def strategy (coins : ProbComp I) (M : I → Bool → view → Bool)
    (D : I → Single k → Bool) : Adv where
  State := I × StoredParity.Circuit.View k
  chooseMessages v := do
    let i ← coins
    pure (M i true v,M i false v,i,v)
  distinguish s ct := pure (D s.1 (s.2,ct))

theorem strategy_size (coins : ProbComp I) {M : I → Bool → view → Bool}
    {D : I → Single k → Bool} {a b : ℕ}
    (hm : ∀ i t, Builds S {M i t} a) (hd : ∀ i, Builds (offered k) {D i} b) :
    Efficient k (strategy k coins M D) ((a+b+1)+(a+b+1)+1) := by
  intro t
  have h := of_coins coins (fun i x ↦ t == D i (send k (M i t x.1) x))
    (fun i ↦ select k t (hm i t) (hd i))
  unfold session
  cases t <;> simpa only [strategy,bind_assoc,LawfulMonad.pure_bind,
    Bool.false_eq_true,ite_true,ite_false,send] using h

end

end FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage
