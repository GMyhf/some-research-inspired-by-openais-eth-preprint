import Paper7.NativeBinaryColumn

/-! Every fixed row program has a computed polynomial address ceiling.
No bound on a private address or temporary register is supplied as advice. -/
namespace Paper7.NativeFamilyBounds
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def termFee:Term k→Fee
  | .var _=>.input
  | .constant n=>.fixed n
  | .bin .plus x y=>.add (termFee x) (termFee y)
  | .bin .stride x y=>.mul (termFee x) (.add (termFee y) (.fixed 1))
  | .bin .minus x _=>termFee x

theorem term_bound (x:Term k) (v:Fin k→ℕ) (N:ℕ) (bounded:∀i,v i≤N):
    x.eval v≤(termFee x).eval N:=by
  induction x with
  | var i=>exact bounded i
  | constant n=>exact le_rfl
  | bin op x y ih jh=>
    cases op with
    | plus=>exact Nat.add_le_add ih jh
    | stride=>exact Nat.mul_le_mul ih (Nat.add_le_add_right jh 1)
    | minus=>exact (Nat.sub_le _ _).trans ih

def familyFee:{k:ℕ}→Family k→Fee
  | _,.empty=>.fixed 0
  | _,.gate x y d _=>.add (.add (termFee x) (termFee y)) (termFee d)
  | _,.seq a b=>.add (familyFee a) (familyFee b)
  | _,.each n a=>(Fee.add .input (termFee n)).subst (familyFee a)
  | _,.branch _ _ a b=>.add (familyFee a) (familyFee b)
  | _,.local_ x a=>(Fee.add .input (termFee x)).subst (familyFee a)

theorem family_bound (F:Family k) (v:Fin k→ℕ) (N:ℕ) (bounded:∀i,v i≤N):
    Inside ((familyFee F).eval N+1) (F.rows v):=by
  induction F generalizing N with
  | empty=>intro r h;simp [Family.rows] at h
  | gate x y d o=>
    intro r hr
    have equality:r=⟨x.eval v,y.eval v,d.eval v,o⟩:=List.mem_singleton.mp hr
    subst r
    have a:=term_bound x v N bounded
    have b:=term_bound y v N bounded
    have c:=term_bound d v N bounded
    change x.eval v<_+_+_+1 ∧ y.eval v<_+_+_+1 ∧ d.eval v<_+_+_+1
    omega
  | seq a b ih jh=>
    intro r hr
    rcases List.mem_append.mp hr with left_|right_
    · have h:=ih v N bounded r left_
      change r.first<_+_+1 ∧ r.second<_+_+1 ∧ r.dst<_+_+1
      omega
    · have h:=jh v N bounded r right_
      change r.first<_+_+1 ∧ r.second<_+_+1 ∧ r.dst<_+_+1
      omega
  | each n a ih=>
    intro r hr
    obtain ⟨j,hj,mem⟩:=List.mem_flatMap.mp hr
    have small:=List.mem_range.mp hj
    have bound:=term_bound n v N bounded
    have ext:∀i,extend v j i≤N+(termFee n).eval N:=by
      intro i
      refine Fin.lastCases ?_ (fun z=>?_) i
      · simp only [extend,Fin.lastCases_last];omega
      · simp only [extend,Fin.lastCases_castSucc]
        exact (bounded z).trans (Nat.le_add_right ..)
    have result_:=ih (extend v j) (N+(termFee n).eval N) ext r mem
    simpa only [familyFee,Fee.eval_subst,Fee.eval] using result_
  | branch x y a b ih jh=>
    intro r hr
    change r∈(if x.eval v=y.eval v then a.rows v else b.rows v) at hr
    split at hr
    · have h:=ih v N bounded r hr
      change r.first<_+_+1 ∧ r.second<_+_+1 ∧ r.dst<_+_+1
      omega
    · have h:=jh v N bounded r hr
      change r.first<_+_+1 ∧ r.second<_+_+1 ∧ r.dst<_+_+1
      omega
  | local_ x a ih=>
    have bound:=term_bound x v N bounded
    have ext:∀i,extend v (x.eval v) i≤N+(termFee x).eval N:=by
      intro i
      refine Fin.lastCases ?_ (fun z=>?_) i
      · simp only [extend,Fin.lastCases_last];omega
      · simp only [extend,Fin.lastCases_castSucc]
        exact (bounded z).trans (Nat.le_add_right ..)
    simpa only [familyFee,Fee.eval_subst,Fee.eval,Family.rows] using
      ih (extend v (x.eval v)) (N+(termFee x).eval N) ext

def feeTerm (x:Term k):Fee→Term k
  | .fixed n=>.constant n
  | .input=>x
  | .add a b=>(feeTerm x a).plus (feeTerm x b)
  | .mul a b=>(feeTerm x a).times (feeTerm x b)

theorem fee_term (f:Fee) (x:Term k) (v:Fin k→ℕ):
    (feeTerm x f).eval v=f.eval (x.eval v):=by
  induction f <;> simp_all only [feeTerm,Term.plus,Term.times_value,Term.eval,Bin.eval,Fee.eval]

#print axioms family_bound
end Paper7.NativeFamilyBounds
