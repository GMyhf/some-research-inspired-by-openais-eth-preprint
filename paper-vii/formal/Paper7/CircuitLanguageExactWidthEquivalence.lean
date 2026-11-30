import Paper7.CircuitLanguageExactWidthFinalFile
import Paper7.CircuitLanguageExactWidthHeader
import Paper7.CircuitLanguageExplicitVerifier

/-! C4, with one fixed machine and sublinear overhead for SAT at every
width, and with a separate fixed machine and overhead for each original
polynomial-time relation. The two machines actually run their compiled
query or header-preparation phase before invoking the assumed solver. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open ReductionLanguages WordSimulation.MultiTape Filter Asymptotics

def Sublinear (f : ℕ→ℕ):Prop:=(fun n : ℕ=>(f n:ℝ)) =o[atTop] (fun n : ℕ=>(n:ℝ))
def Decision (D : Decider) (x : Input) (P : Prop) (T : ℕ):Prop:=
  ∃t≤T,let S:=run D.machine (D.initial x) t
    D.stopped S ∧ (S.register D.accept=true ↔ P)
def AllCircuits : Prop:=
  ∃D : Decider,∃K d : ℕ,∃f : ℕ→ℕ,Sublinear f ∧ ∀(w : ℕ) (c : CircuitEncoding.Circuit (Fin w)),
    let z:=Fields.word (ExplicitFile.word c)
    Decision D z (∃y : Fin w→Bool,c.eval y=true) (K*(z.1+1)^d*2^(f w))
def AllRelations : Prop:=
  ∀V : Verifier,∃D : Decider,∃K d : ℕ,∃f : ℕ→ℕ,Sublinear f ∧ ∀(x : Input) (m : ℕ),
    Decision D (request x m) (∃y : Fin m→Bool,Accepts V.decider (pair x y)) (K*(x.1+m+2)^d*2^(f m))

theorem through {D V : Decider} {i : Fin D.k} {x y : Input} {P Q : Prop} {T U : ℕ}
    (first : Decoder.At D i x y T) (next : Decision V y P U) (meaning:P↔Q):
    Decision (call D i V) x Q (T+1+U):=by
  obtain ⟨t,ht,stop,home,bytes⟩:=first
  obtain ⟨u,hu,end_,yes⟩:=next
  obtain ⟨v,hv,halt,bit⟩:=called D i V x (Fields.bits y) t u stop home
    (by simpa only [Fields.word_bits] using bytes) (by simpa only [Fields.word_bits] using end_)
  rw [Fields.word_bits] at bit
  exact ⟨v,by omega,halt,(congrArg (fun b:Bool=>b=true) bit).to_iff.trans (yes.trans meaning)⟩

theorem forward (given : AllCircuits):AllRelations:=by
  obtain ⟨D,K,d,f,small,solver⟩:=given
  intro V
  obtain ⟨U,i,A,b,generate⟩:=compiled V
  let g:=fun z : ℕ=>A*(z+1)^b
  let k:=fun z : ℕ=>K*(g z+1)^d
  have poly:PolyBound (fun z=>g z+1+k z):=by
    let one:=PolyBound.constant 1
    let G:=(PolyBound.constant A).mul ((PolyBound.identity.add one).pow b)
    exact (G.add one).add ((PolyBound.constant K).mul ((G.add one).pow d))
  obtain ⟨C,e,upper⟩:=poly
  refine ⟨call U i D,C,e,f,small,?_⟩
  intro x m
  let z:=x.1+m+1
  let v:=namedFile V x m
  have first:= (generate x m).1
  have size_:v.1≤g z:=(generate x m).2
  have same:(∃y : Fin m→Bool,(instance_ V x m).eval y=true)↔∃y : Fin m→Bool,Accepts V.decider (pair x y):=
    exists_congr (truth V x m)
  have answer:=through first (solver m (instance_ V x m)) same
  obtain ⟨t,sp,h⟩:=answer
  change t≤g z+1+K*(v.1+1)^d*2^(f m) at sp
  have grow:K*(v.1+1)^d≤k z:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size_ 1) _)
  have one:g z+1≤(g z+1)*2^(f m):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have limit:g z+1+k z≤C*(x.1+m+2)^e:=upper z
  refine ⟨t,sp.trans ((Nat.add_le_add one (Nat.mul_le_mul_right _ grow)).trans ?_),h⟩
  rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ limit

theorem reverse (given : AllRelations):AllCircuits:=by
  obtain ⟨V,vdef⟩:=ExplicitFile.fixed_verifier true
  obtain ⟨R,K,d,f,small,solver⟩:=given V
  obtain ⟨A,b,print⟩:=ListedHeader.packed
  let a:=fun z : ℕ=>A*(z+1)^b
  let g:=fun z : ℕ=>K*(z+z+2)^d
  have poly:PolyBound (fun z=>a z+1+g z):=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    exact (((PolyBound.constant A).mul ((I.add one).pow b)).add one).add
      ((PolyBound.constant K).mul (((I.add I).add (PolyBound.constant 2)).pow d))
  obtain ⟨C,e,cap⟩:=poly
  refine ⟨call ListedHeader.machine ListedHeader.out R,C,e,f,small,?_⟩
  intro w c
  let z:=Fields.word (ExplicitFile.word c)
  have width_:w≤z.1:=by change w≤(Fields.unary w++CircuitEncoding.Code.write c).length;simp [Fields.unary]
  have prepared:Decoder.At ListedHeader.machine ListedHeader.out z (request z w) (a z.1):=print w (CircuitEncoding.Code.write c)
  have meaning:(∃y : Fin w→Bool,Accepts V.decider (pair z y))↔∃y : Fin w→Bool,c.eval y=true:=by
    apply exists_congr;intro y;rw [vdef];exact ExplicitFile.exact c y
  obtain ⟨t,sp,h⟩:=through prepared (solver z w) meaning
  have grow:K*(z.1+w+2)^d≤g z.1:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have mult:a z.1+1≤(a z.1+1)*2^(f w):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine ⟨t,sp.trans ((Nat.add_le_add mult (Nat.mul_le_mul_right _ grow)).trans ?_),h⟩
  rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (cap z.1)

theorem iff_ : AllCircuits ↔ AllRelations:=⟨forward,reverse⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.iff_
