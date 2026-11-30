import Paper7.NormalBarrierSparseWalshCITapeSeedOuter
import Paper7.NormalBarrierSparseWalshCITapeSeedNoncube

/-! The ordinary search from the original circuit file supplies both
field moduli used in the sparse transform. Every seed in this bank
uses the one concrete modulus and one concrete noncube, with the
original expansion/error parameters and clipped sparsity. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery BinaryBasis BinaryModulus TraceSlices Condenser Parameters
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

def Origin.predD (p:Origin) (t:ℕ) := p.d t-1
def Origin.degree (p:Origin) (t:ℕ) := p.predD t+1
theorem Origin.degree_eq (p:Origin) (t:ℕ):p.degree t=p.d t:=Nat.sub_add_cancel (even_degree t 128 p.v).2
def Origin.g (p:Origin) (t:ℕ) := modulus (p.degree t)
def Origin.a (p:Origin) (t:ℕ) := selectedWord (p.g t)
def Origin.lib (p:Origin) (t:ℕ) := library_ (p.g t) (p.a t) p.v (p.b t) (p.m t)

theorem degree_ (t:ℕ):N Origin.source (fun p=>p.degree t):=(d_ t).congr (fun p=>congrArg tally (p.degree_eq t).symm)
theorem order_ (t:ℕ):N Origin.source (fun p=>2^(p.degree t)):=(q_ t).congr
  (fun p=>congrArg (fun k:ℕ=>tally (2^k)) (p.degree_eq t).symm)
theorem modulus_ (t:ℕ) : Computes Origin.source (fun p=>RawTape.bits (p.g t)) :=
  (original_field t).congr (fun p=>congrArg (fun k:ℕ=>RawTape.bits (modulus k)) (p.degree_eq t).symm)
theorem noncube_ (t:ℕ) : Computes Origin.source (fun p=>RawTape.bits (p.a t)) :=
  noncube_file Origin.source (fun p=>p.predD t) (fun p=>p.g t) (modulus_ t) (degree_ t) (order_ t)

theorem expanded (p:Origin) (t:ℕ) (tp:0<t) (sp:0<p.s) :
    ∃loss_:ℕ,128*loss_≤2^(p.degree t) ∧ ∀S:Finset (X p.v),S.card≤4*p.k →
    (2^(p.degree t)-loss_)*S.card≤(visited (fun a x=>maps (p.lib t) a x) S).card := by
  let k:=p.k;let d:=p.degree t;let b:=p.b t;let m:=p.m t
  let g:=p.g t
  have good:Irreducible (divisor g):=(chosen _ (Nat.succ_pos _)).2.1
  letI : Fact (Irreducible (divisor g)):=⟨good⟩
  have ev:Even d:=(congrArg Even (p.degree_eq t)).mpr (even_degree t 128 p.v).1
  obtain ⟨u,hu⟩:=ev
  have third:3∣2^d-1:=by rw [hu,←two_mul];exact even_third _
  have nc:=selected_noncube g third
  have kp:0<k:=lt_min sp (Nat.two_pow_pos _)
  have ub:k≤2^p.v:=min_le_right .. 
  let l:=m*((2^b-1)*(3^outer p.v-1))
  refine ⟨l,?_,?_⟩
  · rw [p.degree_eq]
    exact loss t 128 p.v k _ kp ub (outer_bounds p.v).2
  · intro S sm
    have cap:=sm.trans ((entropy kp ub).1.trans (capacity tp 128 p.v k))
    exact expansion g (selectedWord g) good nc b p.v m S cap

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.noncube_
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.expanded

