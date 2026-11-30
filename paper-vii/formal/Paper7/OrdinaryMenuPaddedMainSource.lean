import Paper7.OrdinaryMenuPaddedFormula
import Paper7.OrdinaryMenuPublicRank
import Paper7.MainUniformScopeOriginal

/-! The old positive unit positions are found inside the direct MAIN layout
of the padded formula. The only input to the scope optimizer consists of
the graph sizes and the literal endpoint table in their original order. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open OrdinaryMenuPublic DefinitionalCNF CNFCloning OrdinaryPermissions MainUniform MainLayout
open SourceUnions HeavyWords NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators
variable {X:Type} {k u r:ℕ} (F:CNF X) (sign:Fin k→Bool) (w:Order X)
abbrev ids:Order (Position (host F sign)):=
  (Order.fin (host F sign).length).sig (fun j=>Order.fin ((host F sign)[j].length))
abbrev vars:Order (X⊕Fin k):=w.sum (Order.fin k)
theorem incidences:(ids F sign).n=lengthSum (host F sign):=by
  rw [(ids F sign).length_eq,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (host F sign) List.length)
variable (b width:ℕ) (sites:0<(ids F sign).n) (groups:0<r) (positive:0<b+width)
def scope:Scope.Source where
  V:=(vars (k:=k) w).n
  F:=(host F sign).length
  I:=(ids F sign).n
  Q:=u+1
  r:=r
  b:=b
  w:=width
  sites:=sites
  nodes:=Nat.zero_lt_succ _
  groups:=groups
  degree_:=positive
  var i:=(vars w).name.symm (owner (host F sign) ((ids F sign).name i))
  fac i:=((ids F sign).name i).1
local notation "data_" => scope (u:=u) F sign w b width sites groups positive
abbrev labelClause:Fin (host F sign).length→Word u (Fin r):=(data_).fgroup
abbrev labelVariable:X⊕Fin k→Word u (Fin r):=fun v=>(data_).vgroup ((vars w).name.symm v)
def packedLabel (x y:Word u (Fin r)):Label (Fin (u+1)) (Fin r):=fun t=>(y t,x t)
local notation "clabel_" => labelClause (u:=u) F sign w b width sites groups positive
local notation "vlabel_" => labelVariable (u:=u) F sign w b width sites groups positive

theorem correspondence (x y:Word u (Fin r)):
    size (main F sign clabel_ vlabel_) (x,y)=multiplicity (data_).var (data_).fac (data_).vgroup (data_).fgroup (packedLabel x y):=by
  let e: {p:Position (host F sign)//main F sign clabel_ vlabel_ p=(x,y)}≃Fiber (data_).var (data_).fac (data_).vgroup (data_).fgroup (packedLabel x y):=
    (ids F sign).name.symm.subtypeEquiv (fun p=>by
      have hv:(data_).var ((ids F sign).name.symm p)=
          (vars w).name.symm (owner (host F sign) p):=by
        change (vars w).name.symm (owner (host F sign) ((ids F sign).name ((ids F sign).name.symm p)))=_
        rw [Equiv.apply_symm_apply]
      have hf:(data_).fac ((ids F sign).name.symm p)=p.1:=by
        change ((ids F sign).name ((ids F sign).name.symm p)).1=_
        rw [Equiv.apply_symm_apply]
      change (clabel_ p.1,vlabel_ (owner (host F sign) p))=(x,y) ↔
        (fun t=>((data_).vgroup ((data_).var ((ids F sign).name.symm p)) t,
          (data_).fgroup ((data_).fac ((ids F sign).name.symm p)) t))=(fun t=>(y t,x t))
      rw [hv,hf]
      change (clabel_ p.1,vlabel_ (owner (host F sign) p))=(x,y) ↔
        (fun t=>(vlabel_ (owner (host F sign) p) t,clabel_ p.1 t))=(fun t=>(y t,x t))
      rw [Prod.ext_iff];constructor
      · rintro ⟨a,c⟩;funext t
        exact Prod.ext (congrFun c t) (congrFun a t)
      · intro z
        have h(t:Fin (u+1)):=congrFun z t
        constructor
        · funext t;exact congrArg Prod.snd (h t)
        · funext t;exact congrArg Prod.fst (h t))
  exact Fintype.card_congr e

theorem direct:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(F:CNF X)(sign:Fin k→Bool)(w:Order X)
    (b width:ℕ)(sites:0<(ids F sign).n)(groups:0<r)(positive:0<b+width),
    let q:=scope (u:=u) F sign w b width sites groups positive
    (∀v,Fintype.card {i:Fin q.I//q.var i=v}≤b)→(∀f,Fintype.card {i:Fin q.I//q.fac i=f}≤width)→
    2*(b+width)*(Fintype.card (Label (Fin q.Q) (Fin r)))^2≤q.I→2*q.Q*r^2≤q.V→
    let P:=A*(q.raw.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t P ∧
      ∀x y:Word u (Fin r),(r^(u+1))^2*size (main F sign q.fgroup (fun v=>q.vgroup ((vars w).name.symm v))) (x,y)≤2*lengthSum (host F sign):=by
  obtain ⟨D,o,A,e,go⟩:=MainUniform.Scope.Source.original
  refine ⟨D,o,A,e,?_⟩;intro F sign w b width sites groups positive q hv hf cap vars_
  obtain ⟨t,ht,ret,_,loads,_⟩:=go q hv hf cap vars_
  refine ⟨t,ht,ret,fun x y=>?_⟩
  have h:=loads (packedLabel x y)
  rw [←correspondence (u:=u) F sign w b width sites groups positive x y] at h
  have n:q.I=lengthSum (host F sign):=incidences F sign
  have d:Fintype.card (Label (Fin q.Q) (Fin q.r))=(r^(u+1))^2:=by
    change Fintype.card (Fin (u+1)→Fin r×Fin r)=_;simp [mul_pow,pow_two]
  simpa only [n,d] using h
end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.direct
