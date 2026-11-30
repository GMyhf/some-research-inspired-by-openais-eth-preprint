import Paper7.FinitePrecisionEliminationScopes
import Paper7.ColorPrefix

/-! A single bucket multiplication and contraction with real lookup
indices and a circuit emitting all new and retained table entries. -/

namespace Paper7.FactorElimination

open Finset TreeDescent FiniteArithmetic HomogeneousCompilation
open scoped BigOperators

variable {m:ℕ} {R S:Type} [CommRing R] [CommRing S] (s:Scopes (m+1))

abbrev Port {m:ℕ} (s:Scopes m) := (f:s.Label) × (↥(s.vars f)→Bool)
abbrev State {m:ℕ} (s:Scopes m) := (Fin m × Bool) ⊕ Port s

def hitBits (f:Hit s) (x:↥(bag s)→Bool) (b:Bool) (j:↥(s.vars f.val)) : Bool :=
  if h:j.val=0 then b else
    x ⟨j.val.pred h,(mem_bag s _).mpr ⟨f,by simp⟩⟩

def keepBits (f:Keep s) (x:↥(tail (s.vars f.val))→Bool) (i:↥(s.vars f.val)) : Bool :=
  x (tail_equiv _ f.property i)

def tableProduct {m:ℕ} (s:Scopes m) (T:Port s→S) (x:Fin m→Bool) : S :=
  ∏f,T ⟨f,fun i=>x i.val⟩

def weighted {m:ℕ} (s:Scopes m) (w:Fin m×Bool→S) (T:Port s→S) : S :=
  ∑x:Fin m→Bool,(∏i,w (i,x i))*tableProduct s T x

noncomputable def localTable (w:Fin (m+1)×Bool→S) (T:Port s→S) : Port (next s)→S
  | ⟨none,x⟩=>w (0,false)*(∏f:Hit s,T ⟨f.val,hitBits s f x false⟩)+
      w (0,true)*(∏f:Hit s,T ⟨f.val,hitBits s f x true⟩)
  | ⟨some f,x⟩=>T ⟨f.val,keepBits s f x⟩

theorem hit_on (f:Hit s) (x:Fin m→Bool) (b:Bool) :
    hitBits s f (fun j=>x j.val) b=fun i=>Fin.cases b x i.val := by
  funext i
  by_cases e:i.val=0
  · simp [hitBits,e]
  · rw [hitBits,dif_neg e]
    exact congrArg (Fin.cases b x) (Fin.succ_pred i.val e)

theorem keep_on (f:Keep s) (x:Fin m→Bool) (b:Bool) :
    keepBits s f (fun j=>x j.val)=fun i=>Fin.cases b x i.val := by
  funext i
  have neq:i.val≠0:=fun e=>f.property ((congrArg (fun k=>k∈s.vars f.val) e).mp i.property)
  exact congrArg (Fin.cases b x) (Fin.succ_pred i.val neq)

theorem eliminated (w:Fin (m+1)×Bool→S) (T:Port s→S) (x:Fin m→Bool) :
    tableProduct (next s) (localTable s w T) x=
      w (0,false)*tableProduct s T (Fin.cases false x)+w (0,true)*tableProduct s T (Fin.cases true x) := by
  classical
  let H (b:Bool) :=∏f:Hit s,T ⟨f.val,fun i=>Fin.cases b x i.val⟩
  let K:=∏f:Keep s,T ⟨f.val,keepBits s f (fun j=>x j.val)⟩
  have split (b:Bool) : tableProduct s T (Fin.cases b x)=H b*K := by
    dsimp only [tableProduct,H,K]
    simp_rw [keep_on s _ x b]
    exact (Fintype.prod_subtype_mul_prod_subtype (fun f=>0∈s.vars f) (fun f=>T ⟨f,fun i=>Fin.cases b x i.val⟩)).symm
  rw [split,split,tableProduct]
  change (∏f:Option (Keep s),localTable s w T ⟨f,fun i=>x i.val⟩)=_
  rw [Fintype.prod_option]
  change (w (0,false)*(∏f:Hit s,T ⟨f.val,hitBits s f (fun j=>x j.val) false⟩)+
    w (0,true)*(∏f:Hit s,T ⟨f.val,hitBits s f (fun j=>x j.val) true⟩))*K=_
  simp_rw [hit_on]
  dsimp only [H]
  ring

def masks (m:ℕ) : (Bool × (Fin m→Bool)) ≃ (Fin (m+1)→Bool) where
  toFun z:=Fin.cases z.1 z.2
  invFun x:=(x 0,fun j=>x j.succ)
  left_inv _:=rfl
  right_inv _:=funext fun i=>Fin.cases rfl (fun _=>rfl) i

theorem step_sum (w:Fin (m+1)×Bool→S) (T:Port s→S) :
    weighted s w T=weighted (next s) (fun j=>w (j.1.succ,j.2)) (localTable s w T) := by
  classical
  unfold weighted
  rw [←(masks m).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl;intro x _
  rw [Fintype.sum_bool,eliminated]
  change ((∏i,w (i,Fin.cases true x i))*tableProduct s T (Fin.cases true x)+
    (∏i,w (i,Fin.cases false x i))*tableProduct s T (Fin.cases false x))=_
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  ring

noncomputable def sideExpr (f:↥(bag s)→Bool) (b:Bool) : Expr R (State s) :=
  .binary .mul (.atom (.inl (.inl (0,b))))
    (finiteProd fun v:Hit s=>.atom (.inl (.inr ⟨v.val,hitBits s v f b⟩)))

noncomputable def stepExpr : Port (next s)→Expr R (State s)
  | ⟨none,x⟩=>.binary .add (sideExpr s x false) (sideExpr s x true)
  | ⟨some f,x⟩=>.atom (.inl (.inr ⟨f.val,keepBits s f x⟩))

noncomputable def step : Circuit R (State s) (State (next s)) :=
  .par (.wiring fun y=>.inl (.inl (y.1.succ,y.2))) (collect (stepExpr s))

private theorem prod_map_aux {I:Type} (φ:R→+*S) (x:I→S) (k:ℕ) (f:Fin k→Expr R I) :
    (prodExpr k f).evalMap φ x=∏i,(f i).evalMap φ x := by
  induction k with
  | zero=>simp [prodExpr,Expr.evalMap,Wire.evalMap]
  | succ k ih=>simp [prodExpr,Expr.evalMap,Op.eval,Fin.prod_univ_succ,ih]

theorem finiteProd_map {I J:Type} [Fintype J] (φ:R→+*S) (x:I→S) (f:J→Expr R I) :
    (finiteProd f).evalMap φ x=∏i,(f i).evalMap φ x := by
  rw [finiteProd,prod_map_aux]
  exact (Fintype.equivFin J).symm.prod_comp (fun j=>(f j).evalMap φ x)

theorem step_value (φ:R→+*S) (w:Fin (m+1)×Bool→S) (T:Port s→S) :
    (step (R:=R) s).evalMap φ (Sum.elim w T)=
      Sum.elim (fun j=>w (j.1.succ,j.2)) (localTable s w T) := by
  funext y
  rcases y with y|⟨_|f,x⟩
  · rfl
  · change (collect _).evalMap φ _ _=_
    rw [ColorPrefix.collect_map]
    simp only [stepExpr,sideExpr,Expr.evalMap,Wire.evalMap,finiteProd_map,Sum.elim_inl,Sum.elim_inr,Op.eval,localTable]
  · change (collect _).evalMap φ _ _=_
    rw [ColorPrefix.collect_map]
    rfl

theorem step_cost : (step (R:=R) s).gates=2^(bag s).card*(2*Fintype.card (Hit s)+3) := by
  classical
  simp only [step,Circuit.gates,zero_add,collect_ops,Fintype.sum_sigma]
  change (∑f:Option (Keep s),∑x:↥((next s).vars f)→Bool,(stepExpr (R:=R) s ⟨f,x⟩).ops)=_
  rw [Fintype.sum_option]
  have fresh (x:↥(bag s)→Bool) : (stepExpr (R:=R) s ⟨none,x⟩).ops=2*Fintype.card (Hit s)+3 := by
    simp [stepExpr,sideExpr,Expr.ops,finiteProd_ops];omega
  simp only [fresh]
  have kept (f:Keep s) (x:↥(tail (s.vars f.val))→Bool) : (stepExpr (R:=R) s ⟨some f,x⟩).ops=0 := rfl
  simp [kept]
  rfl

#print axioms eliminated
#print axioms step_sum
#print axioms step_value
#print axioms step_cost
end Paper7.FactorElimination
