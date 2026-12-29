module
public import FormalProof4FHE.HasteBoots.HayateSumcheckScript

@[expose] public section
/-!
# Scalar WHIR with challenges reconstructed by the verifier

A proof contains received words, the sumcheck coefficients, the
out-of-domain replies and the final table. The verifier obtains all
fold, query and shift randomness during replay. The algebraic check
uses just the queried positions of each received word.
-/
namespace FormalProof4FHE.HasteBoots.HayateWhirScript

open HayateGoldSix (K)
open HayateProfiles (Tape root)
open HayateCandidates HayateChecks HayateSumcheck HayateWhir HayateScript
open HayateSumcheckScript (endpoints)
open HayateQuantumFold (scalar firstBytes)
open WhirCosetEvaluation (inverses)
open WhirFoldTransfer (vertices)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {b k d t n : ℕ} {bs : List Bool} {log : Log}

def round (f : Frame b k d t) (raw : Bytes k) (query : Tape) : Round b k d t :=
  ⟨f,raw,query⟩

def fold (f : Frame b k d t) (c : Claim) : Script (Bytes k) (List.replicate k false) :=
  HayateSumcheckScript.program _ (source f.params f.word) (round f 0 0).line
    ((Nat.sub_le _ _).trans (HayateFold.cost_le f.params.width))
    d k (row (d+k)) (vertices (inverses (root (b+k)) k) f.word) c f.msg

theorem folded (f : Frame b k d t) (c : Claim) {raw : Bytes k} (query : Tape)
    (run : Runs log (fold f c) raw) (pass : endpoints k c f.msg raw) :
    (round f raw query).passed log c :=
  HayateSumcheckScript.recorded _ _ _ _ _ _ _ _ _ _ _ run pass

def ood (s : Book d) (small : d ≤ 18) : Script Tape [false] :=
  .small s.clash (by
    have h := s.clash_count
    have le := Nat.mul_le_mul_right (((2:ℕ)^35)^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    omega)

def query (r : Round b k d t) (s : Book d) (z : Tape) (y : K) : Script Tape [true] :=
  .wide (r.queryTest (row d (s.select (scalar z) y)))

def shift (r : Round b k d t) (c : Claim) (s : Book d) (z : Tape) (y : K) :
    Script Tape [false] :=
  .small _ (((r.points (scalar z) y).count (r.state c) s).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right r.fits 1)).trans (by decide)))

def finalBill (k : ℕ) := List.replicate k false ++ [true]

def bill (k : ℕ) (bs : List Bool) := List.replicate k false ++ false :: true :: false :: bs

inductive Proof : ℕ → List Bool → Type
  | last {b k d t : ℕ} (f : Frame b k d t) (target : Row) : Proof (d+k) (finalBill k)
  | next {b k d t : ℕ} {bs : List Bool} (f : Frame b k d t) (y : K) (rest : Proof d bs) :
      Proof (d+k) (bill k bs)

namespace Proof

def book (p : Proof n bs) : Book n :=
  match p with
  | .last f _ => source f.params f.word
  | .next f _ _ => source f.params f.word

def program {n : ℕ} {bs : List Bool} (p : Proof n bs) (c : Claim) : Script Prop bs :=
  match p with
  | @Proof.last _ _ d _ f target =>
    (fold f c).bind fun raw =>
      let r := round f raw 0
      (Script.wide (r.queryTest target)).map fun q =>
        endpoints _ c f.msg raw ∧ HayateQuery.hits (r.mask target) (firstBytes f.fits q) ∧
          (r.state c).correct d target
  | .next f y rest =>
    (fold f c).bind fun raw =>
      (ood rest.book f.small).bind fun z =>
        (query (round f raw 0) rest.book z y).bind fun q =>
          let r := round f raw q
          (shift r c rest.book z y).bind fun g =>
            (rest.program (r.advance c z y g)).map fun pass => endpoints _ c f.msg raw ∧ pass

theorem recorded {v : Prop} (p : Proof n bs) (c : Claim)
    (run : Runs log (p.program c) v) (accept : v) : Chain log c p.book := by
  induction p generalizing c v with
  | last f target =>
    rw [program] at run
    obtain ⟨raw,hr,more⟩ := Runs.bind run
    obtain ⟨q,hq,rfl⟩ := Runs.map more
    exact .last (round f raw q) c target
      ⟨folded f c q hr accept.1, Runs.wide hq,accept.2⟩
  | next f y rest ih =>
    rw [program] at run
    obtain ⟨raw,hr,more⟩ := Runs.bind run
    obtain ⟨z,hz,more⟩ := Runs.bind more
    obtain ⟨q,hq,more⟩ := Runs.bind more
    obtain ⟨g,hg,more⟩ := Runs.bind more
    obtain ⟨pass,hp,rfl⟩ := Runs.map more
    exact .next (round f raw q) c rest.book z y g
      ⟨folded f c q hr accept.1, Runs.small hz, Runs.wide hq, Runs.small hg⟩
      (ih _ hp accept.2)

theorem recover {v : Prop} (p : Proof n bs) (c : Claim)
    (safe : Safe log) (run : Runs log (p.program c) v) (accept : v) :
    c.holds p.book := HayateWhir.recover safe (p.recorded c run accept)

end Proof

end
end FormalProof4FHE.HasteBoots.HayateWhirScript
