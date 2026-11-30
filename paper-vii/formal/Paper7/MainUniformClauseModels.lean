import Paper7.MainUniformClausePrefix

/-! The values of every OR auxiliary are forced by the original assignment.
The weighted bijection keeps every literal marker on its declared input. -/
noncomputable section
namespace Paper7.MainUniform.ClausePrefix.Raw
open scoped BigOperators
theorem at_name (p:Raw) (x:Fin p.n→Bool) (a:p.Name):
    p.extend_ x (p.name a)=a.elim x (Sum.elim (fun _=>false) (fun s=>p.accum x s.1 (s.2.val+1))):=by simp [extend_]
theorem recover (p:Raw) (x:Fin p.n→Bool):p.project (p.extend_ x)=x:=funext (fun j=>p.at_name x (.inl j))
theorem read_input (p:Raw) (y:Fin p.U→Bool) (z:y p.zero=false) (s:p.Slot):p.read_ y s=p.truth (p.project y) s:=by
  unfold read_ atom truth
  cases h:p.item s with
  | none=>change (y p.zero==true)=false;rw [z];rfl
  | some l=>rfl

theorem left_value (p:Raw) (x:Fin p.n→Bool) (s:p.Slot):
    p.extend_ x (p.prev s)=p.accum x s.1 s.2.val:=by
  unfold prev;by_cases h:s.2.val=0
  · rw [if_pos h,h];exact p.at_name x (.inr (.inl 0))
  · rw [if_neg h];have r:=p.at_name x (.inr (.inr (p.prevSlot s)))
    change p.extend_ x (p.gate (p.prevSlot s))=p.accum x s.1 (s.2.val-1+1) at r
    rwa [Nat.sub_add_cancel (by omega:1≤s.2.val)] at r
theorem last_time (p:Raw) (f:Fin p.c):(p.last f).2.val+1=p.k:=by change p.k-1+1=_;have h:=p.kpos;omega
theorem extended (p:Raw) (x:Fin p.n→Bool):
    p.consistent (p.extend_ x) ↔ p.accepts x:=by
  have g (s:p.Slot):p.extend_ x (p.gate s)=p.accum x s.1 (s.2.val+1):=p.at_name x (.inr (.inr s))
  have zero_:p.extend_ x p.zero=false:=p.at_name x (.inr (.inl 0))
  have step (s:p.Slot):p.extend_ x (p.gate s)=(p.extend_ x (p.prev s)||p.read_ (p.extend_ x) s):=by
    rw [g,p.left_value,p.read_input _ zero_,recover,accum,dif_pos s.2.isLt]
  have end_ (f:Fin p.c):p.extend_ x (p.gate (p.last f))=p.accum x f p.k:=by rw [g,p.last_time];rfl
  exact ⟨fun a f=>(end_ f).symm.trans (a.2.1 f),fun a=>⟨step,fun f=>(end_ f).trans (a f),zero_⟩⟩

theorem forced (p:Raw) (y:Fin p.U→Bool) (valid:p.consistent y):p.extend_ (p.project y)=y:=by
  let x:=p.project y
  have progress (f:Fin p.c) (j:ℕ) (hj:j<p.k):
      y (p.gate (f,⟨j,hj⟩))=p.accum x f (j+1):=by
    induction j with
    | zero=>
      let s:p.Slot:=(f,⟨0,hj⟩)
      have l:y (p.prev s)=false:=by change y (if (0:ℕ)=0 then _ else _)=_;rw [if_pos rfl];exact valid.2.2
      rw [valid.1 s,l,p.read_input _ valid.2.2,accum,dif_pos hj];rfl
    | succ j ih=>
      let s:p.Slot:=(f,⟨j+1,hj⟩)
      have h:=ih (Nat.lt_of_succ_lt hj)
      have l:y (p.prev s)=p.accum x f (j+1):=by
        change y (if j+1=0 then _ else _)=_;rw [if_neg (Nat.succ_ne_zero _)];exact h
      rw [valid.1 s,l,p.read_input _ valid.2.2]
      change _=(p.accum x f (j+1)||if ok:j+1<p.k then p.truth x (f,⟨j+1,ok⟩) else false)
      rw [dif_pos hj]
  funext u;obtain ⟨a,rfl⟩:=p.name.surjective u
  rcases a with v|z|s
  · exact p.at_name x (.inl v)
  · have hz:z=0:=Subsingleton.elim ..;subst z;exact (p.at_name x (.inr (.inl 0))).trans valid.2.2.symm
  · exact (p.at_name x (.inr (.inr s))).trans (progress s.1 s.2.val s.2.isLt).symm

def solutions (p:Raw):{y:Fin p.U→Bool//Satisfies p.plain.var p.plain.fac p.plain.sign y}≃{x:Fin p.n→Bool//p.accepts x} where
  toFun y:=⟨p.project y.val,(p.extended _).mp (by
    have h:= (p.constraints y.val).mp y.property;rw [p.forced _ h];exact h)⟩
  invFun x:=⟨p.extend_ x.val,(p.constraints _).mpr ((p.extended _).mpr x.property)⟩
  left_inv y:=Subtype.ext (p.forced _ ((p.constraints _).mp y.property))
  right_inv x:=Subtype.ext (p.recover x.val)
def sum {S:Type} [CommSemiring S] (p:Raw) (w:ℕ→S):S:=∑x:{x:Fin p.n→Bool//p.accepts x},∏j,literalMark (p.pin j (x.val j)) w
theorem fee {S:Type} [CommSemiring S] (p:Raw) (w:ℕ→S):markedSum p.plain.var p.plain.fac p.plain.sign p.plain.pin w=p.sum w:=by
  let f:=fun x:{x:Fin p.n→Bool//p.accepts x}=>∏j,literalMark (p.pin j (x.val j)) w
  calc
    _=∑x,f (p.solutions x):=by
      apply Finset.sum_congr rfl;intro x _
      let g:=fun j:Fin p.U=>literalMark (p.mark j (x.val j)) w
      change (∏j,g j)=_
      rw [←p.name.prod_comp g,Fintype.prod_sum_type]
      have one (a:Fin 1⊕p.Slot):g (p.name (.inr a))=1:=by simp [g,mark,literalMark]
      simp_rw [one];rw [Finset.prod_const_one,mul_one]
      apply Finset.prod_congr rfl;intro i _;simp only [g,mark,Equiv.symm_apply_apply];rfl
    _=∑x,f x:=p.solutions.sum_comp f
end Paper7.MainUniform.ClausePrefix.Raw
#print axioms Paper7.MainUniform.ClausePrefix.Raw.solutions
#print axioms Paper7.MainUniform.ClausePrefix.Raw.fee
