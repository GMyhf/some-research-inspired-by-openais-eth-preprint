import Paper7.MainUniformFormulaSemantics

/-! The cyclic implications have one and only one satisfying extension.
Only original representatives carry literal inputs, independently of
the number of copies, signs and clauses. -/
noncomputable section
namespace Paper7.MainUniform.CloneIncidence.Plain
open scoped BigOperators
def roots (p:Plain) (x:Fin p.N→Bool) (v:Fin p.V):Bool:=x (p.address (.inl v))
def pull (p:Plain) (x:Fin p.V→Bool) (j:Fin p.N):Bool:=(p.address.symm j).elim x (fun i=>x (p.var i))
theorem pull_at (p:Plain) (x:Fin p.V→Bool) (q:p.Name):p.pull x (p.address q)=q.elim x (fun i=>x (p.var i)):=by simp [pull]
theorem fixed (p:Plain) (x:Fin p.N→Bool):
    (∀u,x u=true→x (p.orbit u)=true)↔(∀i:Fin p.I,x (p.address (.inr i))=p.roots x (p.var i)):=by
  rw [CloneCycle.equal_bits]
  have e:(∀u,x (p.orbit u)=x u)↔(∀v:p.Name,x (p.address (CloneCycle.stage p.var p.I v))=x (p.address v)):=by
    constructor
    · intro h v;simpa only [orbit,Equiv.trans_apply,Equiv.symm_apply_apply] using h (p.address v)
    · intro h u;obtain ⟨v,rfl⟩:=p.address.surjective u;simpa only [orbit,Equiv.trans_apply,Equiv.symm_apply_apply] using h v
  rw [e];apply (CloneCycle.invariants (x:=x∘p.address) p.var p.I le_rfl).trans
  exact ⟨fun h i=>h i i.isLt,fun h i _=>h i⟩

theorem each (p:Plain) (x:Fin p.N→Bool) (r:p.Row):
    (∃i:Fin p.sites,p.clone.fac i=p.factor r ∧ x (p.clone.var i)=p.clone.sign i)↔
    ∃a:p.Port,p.fAt a=p.factor r ∧ x (p.vAt a)=p.sAt a:=by
  constructor
  · rintro ⟨i,f,b⟩;exact ⟨p.position.symm i,f,b⟩
  · rintro ⟨a,f,b⟩;refine ⟨p.position a,?_⟩
    change p.fAt (p.position.symm (p.position a))=_ ∧ x (p.vAt (p.position.symm (p.position a)))=p.sAt _
    simpa only [Equiv.symm_apply_apply] using And.intro f b

theorem data_row (p:Plain) (x:Fin p.N→Bool) (f:Fin p.F):
    (∃a:p.Port,p.fAt a=p.factor (.inl f) ∧ x (p.vAt a)=p.sAt a)↔
      ∃i:Fin p.I,p.fac i=f ∧ x (p.address (.inr i))=p.sign i:=by
  constructor
  · rintro ⟨i|j|j,h,b⟩
    · exact ⟨i,Sum.inl.inj (p.factor.injective h),b⟩
    · exact False.elim (Sum.inr_ne_inl (p.factor.injective h))
    · exact False.elim (Sum.inr_ne_inl (p.factor.injective h))
  · rintro ⟨i,f,b⟩;exact ⟨.inl i,congrArg (fun u=>p.factor (.inl u)) f,b⟩
theorem link_row (p:Plain) (x:Fin p.N→Bool) (j:Fin p.N):
    (∃a:p.Port,p.fAt a=p.factor (.inr j) ∧ x (p.vAt a)=p.sAt a)↔(x j=true→x (p.orbit j)=true):=by
  constructor
  · rintro ⟨i|u|u,h,b⟩
    · exact False.elim (Sum.inl_ne_inr (p.factor.injective h))
    · have e:u=j:=Sum.inr.inj (p.factor.injective h);subst u;change x j=false at b;simp [b]
    · have e:u=j:=Sum.inr.inj (p.factor.injective h);subst u;exact fun _=>b
  · intro h;cases b:x j with
    | false=>exact ⟨.inr (.inl j),rfl,b⟩
    | true=>exact ⟨.inr (.inr j),rfl,h b⟩

theorem models (p:Plain) (x:Fin p.N→Bool):
    Satisfies p.clone.var p.clone.fac p.clone.sign x ↔
      Satisfies p.var p.fac p.sign (p.roots x) ∧ ∀i:Fin p.I,x (p.address (.inr i))=p.roots x (p.var i):=by
  constructor
  · intro h
    have links:= (p.fixed x).mp (fun j=>(p.link_row x j).mp ((p.each x (.inr j)).mp (h (p.factor (.inr j)))))
    refine ⟨?_,links⟩;intro f
    obtain ⟨i,fac,s⟩:= (p.data_row x f).mp ((p.each x (.inl f)).mp (h (p.factor (.inl f))))
    exact ⟨i,fac,(links i).symm.trans s⟩
  · rintro ⟨h,links⟩ f;obtain ⟨j,rfl⟩:=p.factor.surjective f
    apply (p.each x j).mpr
    cases j with
    | inl f=>apply (p.data_row x f).mpr;obtain ⟨i,fac,b⟩:=h f;exact ⟨i,fac,(links i).trans b⟩
    | inr u=>exact (p.link_row x u).mpr ((p.fixed x).mpr links u)
def solutions (p:Plain):
    {x:Fin p.N→Bool//Satisfies p.clone.var p.clone.fac p.clone.sign x}≃{x:Fin p.V→Bool//Satisfies p.var p.fac p.sign x} where
  toFun y:=⟨p.roots y.val,((p.models y.val).mp y.property).1⟩
  invFun z:=⟨p.pull z.val,(p.models _).mpr ⟨by
    have h:p.roots (p.pull z.val)=z.val:=funext (fun j=>p.pull_at z.val (.inl j))
    rw [h];exact z.property,fun i=> (p.pull_at z.val (.inr i)).trans (p.pull_at z.val (.inl (p.var i))).symm⟩⟩
  left_inv y:=by
    apply Subtype.ext;funext v;obtain ⟨a,rfl⟩:=p.address.surjective v
    cases a with
    | inl j=>exact p.pull_at _ (.inl j)
    | inr i=>exact (p.pull_at _ (.inr i)).trans (((p.models y.val).mp y.property).2 i).symm
  right_inv z:=Subtype.ext (funext (fun j=>p.pull_at z.val (.inl j)))
theorem costs {S:Type} [CommSemiring S] (p:Plain) (w:ℕ→S):
    markedSum p.clone.var p.clone.fac p.clone.sign p.clone.pin w=markedSum p.var p.fac p.sign p.pin w:=by
  let v:=fun x:{x:Fin p.V→Bool//Satisfies p.var p.fac p.sign x}=>∏j,literalMark (p.pin j (x.val j)) w
  calc
    _=∑x, v (p.solutions x):=by
      apply Finset.sum_congr rfl;intro x _
      let f:=fun j:Fin p.N=>literalMark (p.marker j (x.val j)) w
      change (∏j,f j)=_
      rw [←p.address.prod_comp f,Fintype.prod_sum_type]
      have term (i:Fin p.I):f (p.address (.inr i))=1:=by simp [f,marker,literalMark]
      simp_rw [term];rw [Finset.prod_const_one,mul_one]
      apply Finset.prod_congr rfl;intro i _;simp only [f,marker,Equiv.symm_apply_apply];rfl
    _=∑x,v x:=p.solutions.sum_comp v
end Paper7.MainUniform.CloneIncidence.Plain
#print axioms Paper7.MainUniform.CloneIncidence.Plain.solutions
#print axioms Paper7.MainUniform.CloneIncidence.Plain.costs
