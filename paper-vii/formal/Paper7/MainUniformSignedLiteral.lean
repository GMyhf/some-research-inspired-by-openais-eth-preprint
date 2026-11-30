import Paper7.MainUniformJetRowMachine
import Paper7.NativeSignedArrayResize

/-! Actual sign extension into the common DAG word width. Both signed
operands are materialized; their values are never unfolded as unary tapes. -/
noncomputable section
namespace Paper7.MainUniform.SignedLiteral
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers Postfix JetCompilation
open NativeHermiteMachine.Coefficients
open FinitePrecision (Word)

def arg (w:ℕ) (a d:ℤ):Arg:=.rational (encode w (a:Word w)) (encode w (d:Word w))
theorem value {S:Type} [CommRing S] [Algebra ℚ S] (w:ℕ) (a d:ℤ) (x:ℕ→S)
    (ha:2*a.natAbs<2^w) (hd:2*d.natAbs<2^w):
    atomValue w x (arg w a d)=algebraMap ℚ S ((a:ℚ)/(d:ℚ)):=by
  change algebraMap ℚ S ((readSigned _ _:ℚ)/(readSigned _ _:ℚ))=_
  rw [read_word _ _ ha,read_word _ _ hd]
theorem legal (b w m:ℕ) (a d:ℤ) (hd:2*d.natAbs<2^w) (nz:d≠0):LeafOK b w m (arg w a d):=by
  refine ⟨⟨encode_length _,encode_length _⟩,?_⟩
  change readSigned _ _≠0;rw [read_word _ _ hd];exact nz
theorem arg_ {α:Type} {s:α→Files.Word} {w:α→ℕ} {a d:α→ℤ} (left:Words.Out s w a) (right:Words.Out s w d):
    Computes s (fun x=>(arg (w x) (a x) (d x)).file):=(constant s [true]).computes.both (left.both right)

theorem single (w:ℕ) (a:ℤ):NativeMonicHorner.dataFile w 1 (fun _=>a)=encode w (a:Word w):=by
  simp [NativeMonicHorner.dataFile,NativeMoment.blocks]

theorem resize {α:Type} {s:α→Files.Word} (old new:α→ℕ) (a:α→ℤ) (positive:∀x,0<old x)
    (fit:∀x,2*(a x).natAbs<2^old x) (n:N s old) (w:N s new) (raw:Words.Out s old a):Words.Out s new a:=by
  let k:=fun x=>old x-1
  let src:=fun x=>pair (tally (k x)) (pair (tally (new x)) (encode (old x) (a x:Word (old x))))
  have eq_ (x:α):k x+1=old x:=by dsimp only [k];have p:=positive x;omega
  have small (x:α) (_:ℕ) (_:True):(a x).natAbs<2^k x:=by
    have h:=fit x;rw [←eq_ x,pow_succ] at h;omega
  have data:Prints src (fun x=>NativeMonicHorner.dataFile (k x+1) 1 (fun _=>a x)):=
    (copy src).second.second.congr (fun x=>by rw [single,eq_])
  have calc_:=NativeSignedArray.resize src k new (fun _=>1) (fun x _=>a x) (fun x j _=>small x j trivial)
    (copy src).first (copy src).second.first (constant src (tally 1)) data
  have prepare:Computes s src:=(minus n (const s 1)).both (w.both raw)
  exact (prepare.then_ calc_.computes).congr (fun x=>single _ _)

theorem small (W:ℕ) (w:2≤W) {z:ℤ} (hz:z.natAbs≤1):2*z.natAbs<2^W:=by
  have h:2^2≤2^W:=Nat.pow_le_pow_right (by decide) w;norm_num at h;omega

theorem negOne {α:Type} {s:α→Files.Word} {w:α→ℕ} (p:∀x,0<w x) (n:N s w):Words.Out s w (fun _=>-1):=by
  apply (Words.arithmetic s w (fun _=>0) (fun _=>1) .sub (Taylor.zero_ s w n) (Taylor.one_ s w p n)).congr
  intro x;simp only [Words.operation,zero_sub]
end Paper7.MainUniform.SignedLiteral
#print axioms Paper7.MainUniform.SignedLiteral.resize
#print axioms Paper7.MainUniform.SignedLiteral.value
