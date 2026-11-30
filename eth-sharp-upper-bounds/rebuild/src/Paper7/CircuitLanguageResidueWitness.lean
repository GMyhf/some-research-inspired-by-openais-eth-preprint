import Paper7.CircuitLanguageResidueGrammar
import Paper7.ReductionVerifierModel

/-! The short verifier receives a single polynomial-width certificate.
The YES word, quotient and original witness occupy consecutive fields.
Unused trailing certificate bits are harmless on both yes and no inputs. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueWitness
open ReductionLanguages Fields ResidueGrammar FiniteThreshold

def budgetC (c e : ℕ):=2+c*2^e
def budgetE (k e : ℕ):=(k+1)*(e+1)
def room (c e k m : ℕ):=budgetC c e*(m+1)^budgetE k e

theorem space (c e k m n : ℕ) (bound : n≤(m+1)^k) :
    2*n+c*(n+1)^e≤room c e k m:=by
  let p:=(m+1)^k
  let big:=(m+1)^budgetE k e
  have pos : 0<p:=by dsimp [p];positivity
  have a : p≤big:=Nat.pow_le_pow_right (by omega : 0<m+1) (by unfold budgetE;nlinarith)
  have b : (m+1)^(k*e)≤big:=Nat.pow_le_pow_right (by omega : 0<m+1) (by unfold budgetE;nlinarith)
  have step_ : n+1≤2*p:=by change n≤p at bound;omega
  have pow_:=Nat.pow_le_pow_left step_ e
  rw [Nat.mul_pow] at pow_
  have scale:p^e=(m+1)^(k*e):=(pow_mul ..).symm
  rw [scale] at pow_
  have y:=Nat.mul_le_mul_left c (pow_.trans (Nat.mul_le_mul_left _ b))
  have z:=Nat.mul_le_mul_left 2 (bound.trans a)
  change _≤(2+c*2^e)*big;rw [Nat.add_mul,Nat.mul_assoc];omega

def evidence (V : Verifier) (c e k : ℕ) (q proof_ : List Bool) : Prop:=
  ∃(d : ℕ) (a b r : List Bool) (n : ℕ) (y z : Fin n→Bool) (s : Fin (c*(n+1)^e)→Bool) (tail : List Bool),
    q=form d a b r ∧ value a=n ∧ n≤d^k ∧ 1<value b ∧ value r<value b ∧
    proof_=List.ofFn y++(List.ofFn z++(List.ofFn s++tail)) ∧
    value b*number z+value r=number y ∧ Accepts V.decider (pair ⟨n,y⟩ s)

theorem exact_ (V : Verifier) (c e k : ℕ) (L : Language)
    (correct : ∀x,L x↔∃s : Fin (c*(x.1+1)^e)→Bool,Accepts V.decider (pair x s)) (q : List Bool):
    Sparse.queryLanguage L k (word q) ↔ ∃z : Fin (room c e k q.length)→Bool,evidence V c e k q (List.ofFn z):=by
  constructor
  · rintro ⟨ask,parse,yes⟩
    rw [bits_word] at parse
    obtain ⟨a,b,r,shape,n,p,rval⟩:=(parsed q ask).mp parse
    obtain ⟨guard,proper,lt,y,z,mem,eq⟩:=(ResidueCertificate.question ..).mp yes
    obtain ⟨s,accepts⟩:=(correct _).mp mem
    have d_le : ask.d≤q.length+1:=by rw [shape];simp [form,unary];omega
    have cap:=space c e k q.length ask.n (guard.trans (Nat.pow_le_pow_left d_le k))
    let prefix_:=List.ofFn y++(List.ofFn z++List.ofFn s)
    let tail:=List.replicate (room c e k q.length-prefix_.length) false
    let proof_:=prefix_++tail
    have short : prefix_.length=2*ask.n+c*(ask.n+1)^e:=by simp [prefix_];omega
    have size : proof_.length=room c e k q.length:=by simp [proof_,tail,short];omega
    let witness:=fun i:Fin (room c e k q.length)=>proof_.get (i.cast size.symm)
    have bytes:List.ofFn witness=proof_:=(List.ofFn_congr size proof_.get).symm.trans (List.ofFn_get proof_)
    refine ⟨witness,ask.d,a,b,r,ask.n,y,z,s,tail,shape,n.symm,guard,p ▸ proper,?_,?_,?_,accepts⟩
    · simpa only [←p,←rval] using lt
    · rw [bytes];simp [proof_,prefix_,List.append_assoc]
    · simpa only [←p,←rval] using eq
  · rintro ⟨_,d,a,b,r,n,y,z,s,_,shape,nfield,guard,proper,lt,_,eq,accepts⟩
    refine ⟨⟨d,n,value b,value r⟩,?_,(ResidueCertificate.question ..).mpr ⟨guard,proper,lt,y,z,(correct _).mpr ⟨s,accepts⟩,eq⟩⟩
    rw [bits_word];exact (parsed ..).mpr ⟨a,b,r,shape,nfield.symm,rfl,rfl⟩
end Paper7.CircuitLanguages.Preparation.ResidueWitness
#print axioms Paper7.CircuitLanguages.Preparation.ResidueWitness.exact_


