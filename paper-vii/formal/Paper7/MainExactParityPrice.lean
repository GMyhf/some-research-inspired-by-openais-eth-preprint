import Paper7.MainExactParityMachine

/-! Count only the group calls actually used by the source representative
traversal. Instantiate the same original visit bound at the new exact jet. -/
namespace Paper7.MainExactParity.Machine
open TreeDescent FiniteArithmetic MainReconstruction MainGroups MainScan MainMeasurements MainScalar MainVisits
open scoped BigOperators Polynomial Classical
variable {R H I V F:Type} [Fintype V] [DecidableEq V] [Fintype F]
def reads:Expr R I→ℕ
  | .atom (.inl _)=>1
  | .atom (.inr _)=>0
  | .binary _ a b=>reads a+reads b

theorem sum_reads [Zero R] (m:ℕ) (z:Fin m→Expr R I):reads (sumExpr m z)=∑i,reads (z i):=by
  induction m with
  | zero=>simp [sumExpr,reads]
  | succ m ih=>simp [sumExpr,reads,ih,Fin.sum_univ_succ]
theorem prod_reads [CommSemiring R] (m:ℕ) (z:Fin m→Expr R I):reads (prodExpr m z)=∑i,reads (z i):=by
  induction m with
  | zero=>simp [prodExpr,reads]
  | succ m ih=>simp [prodExpr,reads,ih,Fin.sum_univ_succ]
theorem finiteSum_reads {J:Type} [Fintype J] [CommSemiring R] (e:J→Expr R I):reads (finiteSum e)=∑i,reads (e i):=by
  rw [finiteSum,sum_reads];exact Equiv.sum_comp (Fintype.equivFin J).symm (fun i=>reads (e i))
theorem finiteProd_reads {J:Type} [Fintype J] [CommSemiring R] (e:J→Expr R I):reads (finiteProd e)=∑i,reads (e i):=by
  rw [finiteProd,prod_reads];exact Equiv.sum_comp (Fintype.equivFin J).symm (fun i=>reads (e i))

theorem cost_bound (q:ℕ) (use:I→Circuit ℚ H (Fin (q+1))) (base:I→ℕ) (extra:ℕ)
    (price:∀i,(use i).gates≤base i+extra) (e:Expr ℚ[X] I):
    (JetGraph.compile q use e).gates≤JetGraph.work q base e+reads e*extra:=by
  apply (JetGraph.compile_bound ..).trans
  induction e with
  | atom w=>cases w with
    | inl i=>simpa only [JetGraph.work,reads,Nat.one_mul] using price i
    | inr c=>simp [JetGraph.work,reads]
  | binary op a b ha hb=>simp only [JetGraph.work,reads,Nat.add_mul];omega

omit [Fintype V] [Fintype F] in
theorem tuple_reads (L:Layout V F) (E B:Finset V) (y:(g:Fin L.ng)→Fin (L.count g)→MainMeasurements.Bounded L.D):
    reads (tupleExpr L.order (measure L.C L.D L.norm) (fixed L E)
      (fun g x=>(Expr.atom (.inl (B,g,x)):Expr ℚ[X] (Key L))) y)=
      Fintype.card (MainMarkedReuse.Visit L.order (measure L.C L.D L.norm) (fixed L E) y):=by
  classical
  by_cases all_:∀g,(first L.order (measure L.C L.D L.norm) y g).1.isSome
  · simp [tupleExpr,all_,finiteProd_reads,finiteSum_reads,reads,MainMarkedReuse.eligible,Fintype.card_sigma]
  · simp [tupleExpr,all_,reads,MainMarkedReuse.eligible,Fintype.card_sigma]

omit [Fintype F] in
theorem count {T:Type} [Fintype T] (L:T→Layout V F) (q:ℕ):
    (∑t,reads (frame (L t) q))=Fintype.card (MainMarkedReuse.All L q):=by
  simp only [frame,word,setSum,finiteSum_reads,reads,zero_add,tuple_reads,Fintype.card_sigma,MainMarkedReuse.touches]
  
noncomputable def groupPrice {J:F→Type} (terms:∀f,List (Finset (J f))) (L:Layout V F) (q:ℕ) (g:Fin L.ng):ℕ:=
  2*(q+1)^2*(∑ f:Local.Factors L g,(((terms f.val).map Finset.card).sum*(2*Fintype.card V+2)+5*(terms f.val).length+1))

theorem original_cost {J:F→Type} (terms:∀f,List (Finset (J f))) (k:F→ℕ) (b Q:ℕ)
    (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V)
    (row:(Σ f,J f)→V→ℚ[X]) (a rows D s:ℕ) (groups:∀t,(L t).ng≤a)
    (rowCount:∀t,(∑g,(L t).count g)≤rows) (height:∀t,(L t).D≤D) (sizes:∀t g,(L t).size g≤s):
    let q:=qex (budget terms k) b Q
    (make terms k b Q p inj L M row).gates≤
      (∑t,JetGraph.work q (fun u:Key (L t)=>groupPrice terms (L t) q u.2.1) (frame (L t) q))+
      2*Q*(q+1)+(2*Q*a*corrections (Fintype.card V) q*(2*D+1)^rows*2^s)*(M.card+(q+1)):=by
  let q:=qex (budget terms k) b Q
  let cost t:=JetGraph.work q (fun u:Key (L t)=>groupPrice terms (L t) q u.2.1) (frame (L t) q)
  have each (t:Fin Q):(nodeGraph terms (L t) M q row (p t)).gates≤cost t+reads (frame (L t) q)*(M.card+(q+1)):=by
    apply cost_bound
    intro u
    exact (Local.local_cost terms (L t) M q row (p t) _ _ _).trans_eq (Nat.add_assoc ..)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,count] at total
  have visits: Fintype.card (MainMarkedReuse.All L q)≤2*Q*a*corrections (Fintype.card V) q*(2*D+1)^rows*2^s:=by
    simpa only [Fintype.card_fin] using
      (MainMarkedReuse.original_count L q row p (localFactor (R:=ℚ) terms) (fun _ _=>1)).trans
        (total_visits L p q a rows D s groups rowCount height sizes row (localFactor (R:=ℚ) terms) (fun _ _=>1))
  have fee:=Nat.mul_le_mul_right (M.card+(q+1)) visits
  change (CircuitFamily.bundle Q _).gates+(readout Q q p inj).compile.gates≤(∑t,cost t)+_+_
  rw [CircuitFamily.bundle_cost,Expr.compile_ops,readout_cost]
  change (∑t,(nodeGraph terms (L t) M q row (p t)).gates)+2*Q*(q+1)≤
    (∑t,cost t)+2*Q*(q+1)+(2*Q*a*corrections (Fintype.card V) q*(2*D+1)^rows*2^s)*(M.card+(q+1))
  omega

end Paper7.MainExactParity.Machine
#print axioms Paper7.MainExactParity.Machine.original_cost
