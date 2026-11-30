import Paper7.HamiltonianFactorFamily

/-! Open finite factor graphs can be joined by summing a boundary once.
All factors keep their original bounded arity and their literal weights.
The construction adds the two numbers of factors and exposes the exact
new count of internal variables. -/
noncomputable section
namespace Paper7.HamiltonianNetwork
open TreeDescent MvPolynomial
open scoped BigOperators Classical
variable {K I A B C O:Type} [Field K] {a:ℕ}

structure Rows (B A I K:Type) (a:ℕ) where
  F:Type
  finite:Fintype F
  ports:F→Fin a→B
  weight:F→(Fin a→A)→Wire K I
attribute [instance] Rows.finite

def Rows.value (r:Rows B A I K a) (x:B→A):MvPolynomial I K:=
  ∏f,Wire.evalMap MvPolynomial.C X (r.weight f (x∘r.ports f))

def Rows.reindex (r:Rows B A I K a) (h:B→C):Rows C A I K a:=
  ⟨r.F,r.finite,fun f=>h∘r.ports f,r.weight⟩

def Rows.union (r q:Rows B A I K a):Rows B A I K a:=
  ⟨r.F⊕q.F,inferInstance,Sum.elim r.ports q.ports,Sum.elim r.weight q.weight⟩

def Rows.empty:Rows B A I K a:=⟨Empty,inferInstance,Empty.elim,Empty.elim⟩

theorem Rows.reindexed (r:Rows B A I K a) (h:B→C) (x:C→A):(r.reindex h).value x=r.value (x∘h):=rfl
theorem Rows.united (r q:Rows B A I K a) (x:B→A):(r.union q).value x=r.value x*q.value x:=by
  unfold value union;rw [Fintype.prod_sum_type];rfl

structure Open (B A I K:Type) (a:ℕ) where
  H:Type
  finite:Fintype H
  rows:Rows (B⊕H) A I K a
attribute [instance] Open.finite

variable [Fintype A]

def Open.value (q:Open B A I K a) (x:B→A):MvPolynomial I K:=
  ∑h:q.H→A,q.rows.value (Sum.elim x h)

theorem split_sum {S T:Type} [Fintype S] [Fintype T] {R:Type*} [AddCommMonoid R] (f:((S⊕T)→A)→R):
    (∑x:(S⊕T)→A,f x)=∑s:S→A,∑t:T→A,f (Sum.elim s t):=by
  rw [←(Equiv.sumArrowEquivProdArrow S T A).symm.sum_comp,Fintype.sum_prod_type];rfl

def Open.join (q:Open B A I K a) (r:Rows (O⊕(C⊕B)) A I K a) [Fintype C] [Fintype B]:Open O A I K a:=
  ⟨C⊕(B⊕q.H),inferInstance,
    (r.reindex (Sum.elim Sum.inl (Sum.elim (fun c=>.inr (.inl c)) (fun b=>.inr (.inr (.inl b)))))).union
    (q.rows.reindex (Sum.elim (fun b=>.inr (.inr (.inl b))) (fun h=>.inr (.inr (.inr h)))))⟩

theorem allSum {T R:Type} [AddCommMonoid R] {u v:Fintype T} {f g:T→R} (same:∀x,f x=g x):
    (∑x∈@Finset.univ T u,f x)=∑x∈@Finset.univ T v,g x:=by
  apply Finset.sum_congr _ (fun x _=>same x);ext;simp

theorem Open.joined (q:Open B A I K a) (r:Rows (O⊕(C⊕B)) A I K a) [Fintype C] [Fintype B] (x:O→A):
    (q.join r).value x=∑c:C→A,∑b:B→A,r.value (Sum.elim x (Sum.elim c b))*q.value b:=by
  unfold value
  let v:=fun (c: C → A) (h:B⊕q.H→A)=>(q.join r).rows.value (Sum.elim x (Sum.elim c h))
  trans ∑ c : C → A, ∑ h : B⊕q.H → A, v c h
  · have e:=split_sum (S:=C) (T:=B⊕q.H) (fun h=>(q.join r).rows.value (Sum.elim x h))
    exact (allSum (fun _=>rfl)).trans (e.trans (allSum (fun _=>allSum (fun _=>rfl))))
  apply Finset.sum_congr rfl;intro c _
  trans ∑ b : B → A, ∑ h : q.H → A, v c (Sum.elim b h)
  · have e:=split_sum (S:=B) (T:=q.H) (v c)
    exact (allSum (fun _=>rfl)).trans (e.trans (allSum (fun _=>allSum (fun _=>rfl))))
  apply Finset.sum_congr rfl;intro b _
  dsimp only [v]
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro h _
  unfold join;rw [Rows.united,Rows.reindexed,Rows.reindexed]
  congr 1
  · apply congrArg r.value;funext t;rcases t with z|z
    · rfl
    · rcases z with z|z <;>rfl
  · apply congrArg q.rows.value;funext t;cases t <;>rfl

end Paper7.HamiltonianNetwork
#print axioms Paper7.HamiltonianNetwork.Open.joined
