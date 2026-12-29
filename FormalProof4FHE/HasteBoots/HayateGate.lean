module
public import FormalProof4FHE.HasteBoots.HayateTransform

@[expose] public section
/-!
# Per-gate coefficient witnesses

The same candidate supplies a gate's low and high digit halves,
the polynomial external products, and the virtual monomial test.
Only the public accumulator at the handoff needs to agree between
the two roles. The witnesses below reconstruct a canonical trace
without consulting a reference PBS output.
-/
namespace FormalProof4FHE.HasteBoots.HayateGate

open HayateRadix (F p)
open HayateBundles (Tuple)
open HayateHadamard (Data)
open HayateProjection
open HayateTransform
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput GoldPbsCorrect GoldPbsExtracts)
open NativeBlindRotation (StepTrace ValidStep ValidTrace)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace Trace
open NativeBlindRotation (Control Controls Cipher)
variable {q n levels dim bits exponent : ℕ} {acc out : Cipher q n}

/-- A satisfying step fixes the two intermediate polynomials as well
    as the external product and output. -/
theorem step {control : Control q n levels} {t : StepTrace q n}
    (ok : ValidStep bits control exponent acc t) :
    t = NativeBlindRotation.makeStep bits control exponent acc := by
  rcases t with ⟨p,d,e,o⟩
  obtain ⟨hp,hd,he,ho⟩ := ok
  dsimp only at hp hd he ho
  rw [ho,he,hd,hp]
  rfl

theorem blind {cs : Controls q n levels} {ts : List (StepTrace q n)}
    (ok : ValidTrace bits cs acc ts out) :
    ts = NativeBlindRotation.makeTrace bits cs acc := by
  induction cs generalizing acc ts with
  | nil => cases ts <;> simp_all [ValidTrace, NativeBlindRotation.makeTrace]
  | cons c rest ih =>
    rcases c with ⟨control,exponent⟩
    cases ts with
    | nil => simp [ValidTrace] at ok
    | cons t ts =>
      obtain ⟨hs,ht⟩ := ok
      rw [ih ht, step hs]
      rfl

variable [NeZero n]

theorem switching {key : NativeKeySwitch.Key q n levels} {shape : dim ≤ n}
    {y : NativePublic.Ciphertext q dim} {t : CanonicalKeySwitch.Trace q n}
    (ok : CanonicalKeySwitch.Valid bits key shape acc t y) :
    t = CanonicalKeySwitch.makeTrace bits key acc := by
  rcases t with ⟨a,b⟩
  obtain ⟨ha,hb,_⟩ := ok
  dsimp only at ha hb
  rw [hb,ha]
  rfl

variable {br ks stride bs ss : ℕ} {shape : dim ≤ n}
    {key : NativePBS.PublicKey q n dim br ks} {x : NativePBS.Inputs q dim}
    {y : NativePublic.Ciphertext q dim} {t : CanonicalPBS.Trace q n}

theorem agrees (ok : CanonicalPBS.Relation bs ss stride shape key x y t) :
    t = CanonicalPBS.makeTrace bs ss stride key x := by
  rcases t with ⟨r,a,k⟩
  obtain ⟨hr,hk⟩ := ok
  have rot := blind hr
  have sw := switching hk
  have mid := NativeBlindRotation.validTrace_output _ _ _ _ _ hr
  dsimp only at rot sw mid
  rw [rot,sw,mid]
  rfl

/-- The public extractor returns precisely the supplied arithmetic trace. -/
theorem exactTrace (ok : CanonicalPBS.Relation bs ss stride shape key x y t) :
    CanonicalPBS.extract bs ss stride shape key x y = some t := by
  rw [CanonicalPBS.extract, ite_eq_left (CanonicalPBS.relation_output _ _ _ _ _ _ _ _ ok).symm,
    agrees ok]

end Trace

abbrev Round := Fin 728
abbrev Padded := Fin 1024
abbrev States := Fin 729 → Pair
def slot (i : Round) : Padded := ⟨i.val,by omega⟩
def front (x : GoldPbsInstance) :=
  NativePublic.frontend (n := 1024) x.stride x.input.1 x.input.2
def start (x : GoldPbsInstance) := NativePBS.initial (front x)
def plan (x : GoldPbsInstance) (i : Round) := (front x).rotations i

def blind (x : GoldPbsInstance) (acc : Pair) := ∃ trace,
  ValidTrace 8 (NativePBS.controls x.key (front x)) (start x) trace acc
def switched (x : GoldPbsInstance) (acc : Pair) (y : GoldPbsOutput) := ∃ trace,
  CanonicalKeySwitch.Valid 5 x.key.switching (by decide) (NativePBS.bias acc) trace y

/-- The extractor must also match the handoff that both roles used. -/
def faithful (x : GoldPbsInstance) (acc : Pair) (y : GoldPbsOutput) :=
  ∃ t : CanonicalPBS.Trace p 1024, t.accumulator = acc ∧
    CanonicalPBS.extract 8 5 x.stride (by decide) x.key x.input y = some t ∧
    CanonicalPBS.Relation 8 5 x.stride (by decide) x.key x.input y t

theorem recover {x : GoldPbsInstance} {acc : Pair} {y : GoldPbsOutput}
    (b : blind x acc) (s : switched x acc y) : faithful x acc y := by
  obtain ⟨r,hr⟩ := b
  obtain ⟨w,hw⟩ := s
  refine ⟨⟨r,acc,w⟩,rfl,Trace.exactTrace ?_,hr,hw⟩
  exact ⟨hr,hw⟩

theorem faithful.result {x : GoldPbsInstance} {acc : Pair} {y : GoldPbsOutput}
    (h : faithful x acc y) : GoldPbsCorrect x y ∧ GoldPbsExtracts x y := by
  obtain ⟨t,_,ext,rel⟩ := h
  exact ⟨CanonicalPBS.relation_output _ _ _ _ _ _ _ _ rel, t,ext,rel⟩

theorem finish {x : GoldPbsInstance} {acc : Pair} {y : GoldPbsOutput}
    (b : blind x acc) (s : switched x acc y) :
    GoldPbsCorrect x y ∧ GoldPbsExtracts x y :=
  (recover b s).result

structure BlindRows where
  digits : Round → Coeff
  products : Padded → Pair

namespace BlindRows

variable (a : BlindRows)

def trace (x : States) (i : Round) : StepTrace p 1024 :=
  let d := diff (a.digits i)
  let z := a.products (slot i)
  ⟨x i.castSucc+d,d,z,x i.castSucc+z⟩

def moves (x : States) := ∀ i : Round, x i.succ = x i.castSucc + a.products (slot i)

theorem certify (st : GoldPbsInstance) (acc : Pair) (x : States)
    (first : x 0 = start st) (last : x (Fin.last 728) = acc) (link : a.moves x)
    (rot : ∀ i : Round, Rotated (plan st i) (x i.castSucc) (diff (a.digits i)))
    (mult : ∀ i : Round, a.products (slot i) =
      NativeBlindRotation.externalProduct 8 (st.key.blind i) (diff (a.digits i))) :
    ValidTrace 8 (NativePBS.controls st.key (front st)) (start st) (List.ofFn (a.trace x)) acc := by
  rw [← first,← last]
  apply AccumulatorTrace.validTrace_indexed 8 728
    (fun i => (st.key.blind i,plan st i)) x (a.trace x)
  · intro i
    exact ⟨rot i,(add_sub_cancel_left _ _).symm,mult i,rfl⟩
  exact fun i => (link i).symm

theorem recover (st : GoldPbsInstance) (acc : Pair) (x : States)
    (first : x 0 = start st) (last : x (Fin.last 728) = acc) (link : a.moves x)
    (rot : ∀ i : Round, Rotated (plan st i) (x i.castSucc) (diff (a.digits i)))
    (mult : ∀ i : Round, a.products (slot i) =
      NativeBlindRotation.externalProduct 8 (st.key.blind i) (diff (a.digits i))) :
    blind st acc :=
  ⟨_,a.certify st acc x first last link rot mult⟩

end BlindRows

variable {r d t g n : ℕ} {u : Tuple r} {gate : Fin (g+1)}
    {m : Data r d t 16 g} {s : HayateGkr.Data (Tuple r) 17 n}
    {st : GoldPbsInstance} {a : BlindRows}

structure Main (m : Data r d t 16 g) (s : HayateGkr.Data (Tuple r) 17 n)
    (u : Tuple r) (gate : Fin (g+1)) (st : GoldPbsInstance) (a : BlindRows) : Prop where
  digits : ∀ i, MainDigits s u (a.digits i)
  product : ∀ i, External m u gate (st.key.blind i) (a.digits i) (a.products (slot i))

theorem Main.read (h : Main m s u gate st a) (hm : m.valid u) (hs : s.valid u)
    (i : Round) : a.products (slot i) =
      NativeBlindRotation.externalProduct 8 (st.key.blind i) (diff (a.digits i)) :=
  (h.product i).coeff (h.digits i) hm hs

/-- Omitted rows are structurally zero. At stored inactive positions,
    the key operands are zero and the product check forces the output
    to be zero regardless of the private digit. -/
def PaddedKeys (m : Data r d t 16 g) (u : Tuple r) (gate : Fin (g+1)) (a : BlindRows) :=
  ∀ j : Padded, 728 ≤ j.val → a.products j = 0 ∨ ∀ b i, ∃ x,
    atSum m u gate x (fun _ => 0) (ntt (a.products j b) i)

theorem PaddedKeys.zero (h : PaddedKeys m u gate a) (hm : m.valid u)
    (j : Padded) (hj : 728 ≤ j.val) : a.products j = 0 := by
  rcases h j hj with free|key
  · exact free
  funext b
  apply BlindRotationNTT.transform_injective 10 NativeNTTRoots.goldilocksMain
    NativeNTTRoots.goldilocksMain_primitive
  change ntt (a.products j b) = ntt 0
  rw [map_zero]
  funext i
  obtain ⟨_,data⟩ := key b i
  simpa only [mul_zero,Finset.sum_const_zero,Pi.zero_apply] using data.sum hm

end
end FormalProof4FHE.HasteBoots.HayateGate
