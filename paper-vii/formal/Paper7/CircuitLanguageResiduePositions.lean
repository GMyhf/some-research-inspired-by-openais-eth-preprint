import Paper7.CircuitLanguageResidueReadback
import Paper7.CircuitLanguageResidueWitness
import Paper7.WordMultiTapeUniformTableau

/-! Offsets and lengths on the original paired tape. All offsets are
actual printed template terms formed by ordinary numerical additions.
No field length or bit is supplied externally to the verifier. -/
namespace Paper7.CircuitLanguages.Preparation.ResiduePositions
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

structure Shape (α : Type) where
  d : α
  a : α
  b : α
  c : α
  n : α
def Shape.map (f : α→β) (q : Shape α):Shape β:=⟨f q.d,f q.a,f q.b,f q.c,f q.n⟩
structure Layout (α : Type) where
  size : α
  q : α
  ah : α
  av : α
  bh : α
  bv : α
  ch : α
  cv : α
  y : α
  z : α
  cert : α
  end_ : α

def positions (sum : α→α→α) (succ_ : α→α) (s : Shape α) (w : α):Layout α:=
  let size:=sum (succ_ s.d) (sum (sum (succ_ s.a) s.a) (sum (sum (succ_ s.b) s.b) (sum (succ_ s.c) s.c)))
  let q:=succ_ size
  let ah:=sum q (succ_ s.d)
  let av:=sum ah (succ_ s.a)
  let bh:=sum av s.a
  let bv:=sum bh (succ_ s.b)
  let ch:=sum bv s.b
  let cv:=sum ch (succ_ s.c)
  let y:=sum cv s.c
  let z:=sum y s.n
  let cert:=sum z s.n
  ⟨size,q,ah,av,bh,bv,ch,cv,y,z,cert,sum cert w⟩
def at_ (s : Shape ℕ) (w : ℕ):=positions (·+·) (·+1) s w
def terms (s : Shape (Term k)) (w : Term k):=positions Term.plus ResidueVerdict.next s w
def Shape.values (s : Shape (Term k)) (v : Fin k→ℕ):=s.map (Term.eval v)
def Layout.map (f : α→β) (s : Layout α):Layout β:=
  ⟨f s.size,f s.q,f s.ah,f s.av,f s.bh,f s.bv,f s.ch,f s.cv,f s.y,f s.z,f s.cert,f s.end_⟩
theorem evaluated (s : Shape (Term k)) (w : Term k) (v : Fin k→ℕ) :
    (terms s w).map (Term.eval v)=at_ (s.values v) (w.eval v):=rfl

def certWidth (c e : ℕ) (n : Term k):=(Term.constant c).times (UniformTableau.Fixed.power (ResidueVerdict.next n) e)
theorem cert_value (c e : ℕ) (n : Term k) (v : Fin k→ℕ) :
    (certWidth c e n).eval v=c*(n.eval v+1)^e:=by
  simp only [certWidth,Term.times_value,UniformTableau.Fixed.power_value,ResidueVerdict.next,Term.plus,Term.eval,Bin.eval]

def heads (z : α) (s : Shape α) (l : Layout α):List (α×α):=[(z,l.size),(l.q,s.d),(l.ah,s.a),(l.bh,s.b),(l.ch,s.c)]
theorem fits (s : Shape ℕ) (w N : ℕ) (cap : (at_ s w).end_≤N) :
    let l:=at_ s w
    (∀p∈heads 0 s l,p.1+p.2<N) ∧ l.av+s.a≤N ∧ l.bv+s.b≤N ∧ l.cv+s.c≤N ∧
      l.y+s.n≤N ∧ l.z+s.n≤N ∧ l.cert+w≤N ∧ s.n≤N:=by
  dsimp only [at_,positions] at cap ⊢
  constructor
  · intro p hp;simp only [heads,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  · omega

theorem source_size (s : Shape ℕ) (w : ℕ) (a b c : List Bool) (aa : a.length=s.a) (bb : b.length=s.b) (cc : c.length=s.c) :
    (ResidueGrammar.form s.d a b c).length=(at_ s w).size:=by
  simp [ResidueGrammar.form,ResidueGrammar.sized,Fields.unary,at_,positions,aa,bb,cc];omega

end Paper7.CircuitLanguages.Preparation.ResiduePositions
#print axioms Paper7.CircuitLanguages.Preparation.ResiduePositions.fits
