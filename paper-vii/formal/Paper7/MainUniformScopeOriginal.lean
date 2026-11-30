import Paper7.MainUniformScopeOwners

/-! Original source scope design with an ordinary deterministic clock.
Only sizes and true incidence endpoints occur in the input; the two
source capacity inequalities imply the power bound needed internally. -/
noncomputable section
namespace Paper7.MainUniform.Scope.Source
open MainLayout NativeDfsControl NativeDfsControl.Files Numbers Labels
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def raw (c:Source):Word:=pair (tuple (k:=7) ![c.V,c.F,c.I,c.Q,c.r,c.b,c.w])
  (pair (bank c.V c.I (expand (fun i=>(c.var i).val))) (bank c.F c.I (expand (fun i=>(c.fac i).val))))
def vgroup (c:Source) (v:Fin c.V) (t:Fin c.Q):Fin c.r:=c.groupAt (finSumFinEquiv (.inl v)) t
def fgroup (c:Source) (f:Fin c.F) (t:Fin c.Q):Fin c.r:=c.groupAt (finSumFinEquiv (.inr f)) t

theorem pool_bound (c:Source) (bins:2*(c.b+c.w)*(Fintype.card (Label (Fin c.Q) (Fin c.r)))^2≤c.I):c.words≤c.I:=by
  have d:Fintype.card (Label (Fin c.Q) (Fin c.r))=c.words*c.words:=by simp [Label,words,Fintype.card_prod,mul_pow]
  rw [d] at bins
  have w:0<c.words:=Nat.pow_pos c.groups
  have pair:=Nat.mul_pos w w
  have dec:0<2*(c.b+c.w):=Nat.mul_pos (by decide) c.degree_
  calc c.words≤c.words*c.words:=Nat.le_mul_of_pos_right _ w
       _≤(c.words*c.words)^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ pair
       _≤2*(c.b+c.w)*(c.words*c.words)^2:=Nat.le_mul_of_pos_left _ dec
       _≤c.I:=bins

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀c:Source,
    (∀v,Fintype.card {i:Fin c.I // c.var i=v}≤c.b)→
    (∀f,Fintype.card {i:Fin c.I // c.fac i=f}≤c.w)→
    2*(c.b+c.w)*(Fintype.card (Label (Fin c.Q) (Fin c.r)))^2≤c.I→2*c.Q*c.r^2≤c.V→
    let P:=A*(c.raw.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word c.raw) (Fields.word c.directory) t P ∧
      (∀f,(∀i,c.fac i≠f)→∀t,c.fgroup f t=default) ∧
      (∀u,Fintype.card (Label (Fin c.Q) (Fin c.r))*multiplicity c.var c.fac c.vgroup c.fgroup u≤2*c.I) ∧
      (∀t g,c.r*Fintype.card {x:Fin c.V // c.vgroup x t=g}≤2*c.V):=by
  obtain ⟨D,o,A,e,go⟩:=Input.printed
  refine ⟨D,o,A,e,?_⟩;intro c hv hf bins group_
  let a:Input:=⟨c,c.pool_bound bins⟩
  obtain ⟨t,ht,ok⟩:=go a
  have eqv:c.vgroup=c.chosen.1:=funext (fun v=>funext (variable_group c v))
  have eqf:c.fgroup=repair c.fac c.chosen.2:=funext (fun v=>funext (factor_group c v))
  refine ⟨t,ht,ok,?_⟩
  rw [eqv,eqf]
  exact bounds c hv hf bins group_

end Paper7.MainUniform.Scope.Source
#print axioms Paper7.MainUniform.Scope.Source.pool_bound
#print axioms Paper7.MainUniform.Scope.Source.original
