import Paper7.MainExactParityPrice

/-! A closed price for all sparse local factors and all marker visits. The
remaining term measures the actual addition/product traversal written in the
source, including the sums of empty and missing representative classes. -/
namespace Paper7.MainExactParity.Machine
open TreeDescent MainReconstruction MainGroups MainVisits
open scoped Polynomial BigOperators Classical
variable {I V F:Type} [Fintype V] [DecidableEq V] [Fintype F]

theorem cost_uniform (q c:ℕ) (base:I→ℕ) (bound:∀i,base i≤c) (e:Expr ℚ[X] I):
    JetGraph.work q base e≤reads e*c+e.ops*(2*(q+1)^2):=by
  induction e with
  | atom w=>cases w with
    | inl i=>simpa only [JetGraph.work,reads,Expr.ops,Nat.one_mul,Nat.zero_mul,Nat.add_zero] using bound i
    | inr _=>simp [JetGraph.work,reads,Expr.ops]
  | binary op a b ha hb=>simp only [JetGraph.work,reads,Expr.ops,Nat.add_mul,Nat.one_mul];omega

noncomputable def allPrice {J:F→Type} (n q:ℕ) (terms:∀f,List (Finset (J f))):ℕ:=
  2*(q+1)^2*(∑ f,(((terms f).map Finset.card).sum*(2*n+2)+5*(terms f).length+1))

omit [DecidableEq V] in
theorem price_le {J:F→Type} (terms:∀f,List (Finset (J f))) (L:Layout V F) (q:ℕ) (g:Fin L.ng):
    groupPrice terms L q g≤allPrice (Fintype.card V) q terms:=by
  unfold groupPrice allPrice
  apply Nat.mul_le_mul_left
  let b (f:F):=((terms f).map Finset.card).sum*(2*Fintype.card V+2)+5*(terms f).length+1
  change (∑f:Local.Factors L g,b f.val)≤∑f,b f
  rw [Finset.sum_coe_sort (Finset.univ.filter (fun f=>L.owner f=g)) b]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem equation_eleven {J:F→Type} (terms:∀f,List (Finset (J f))) (k:F→ℕ) (b Q:ℕ)
    (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V)
    (row:(Σ f,J f)→V→ℚ[X]) (a rows D s:ℕ) (groups:∀t,(L t).ng≤a)
    (rowCount:∀t,(∑g,(L t).count g)≤rows) (height:∀t,(L t).D≤D) (sizes:∀t g,(L t).size g≤s):
    let q:=qex (budget terms k) b Q
    let Jex:=q+1
    let N:=2*Q*a*corrections (Fintype.card V) q*(2*D+1)^rows*2^s
    (make terms k b Q p inj L M row).gates≤
      (∑t,(frame (L t) q).ops)*(2*Jex^2)+2*Q*Jex+
      N*(allPrice (Fintype.card V) q terms+(M.card+Jex)):=by
  let q:=qex (budget terms k) b Q
  let N:=2*Q*a*corrections (Fintype.card V) q*(2*D+1)^rows*2^s
  let c:=allPrice (Fintype.card V) q terms
  apply (original_cost terms k b Q p inj L M row a rows D s groups rowCount height sizes).trans
  have each (t:Fin Q):=cost_uniform q c (fun u:Key (L t)=>groupPrice terms (L t) q u.2.1)
    (fun u=>price_le terms (L t) q u.2.1) (frame (L t) q)
  have parts:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,count] at parts
  have nv:Fintype.card (MainMarkedReuse.All L q)≤N:=by
    exact (MainMarkedReuse.original_count L q row p (localFactor (R:=ℚ) terms) (fun _ _=>1)).trans
      (by simpa only [Fintype.card_fin] using (total_visits L p q a rows D s groups rowCount height sizes
          row (localFactor (R:=ℚ) terms) (fun _ _=>1)))
  have fees:=Nat.mul_le_mul_right c nv
  change (∑t,JetGraph.work q (fun u:Key (L t)=>groupPrice terms (L t) q u.2.1) (frame (L t) q))+
    2*Q*(q+1)+N*(M.card+(q+1))≤(∑t,(frame (L t) q).ops)*(2*(q+1)^2)+2*Q*(q+1)+N*(c+(M.card+(q+1)))
  rw [Nat.mul_add N c (M.card+(q+1))]
  omega
end Paper7.MainExactParity.Machine
#print axioms Paper7.MainExactParity.Machine.equation_eleven
