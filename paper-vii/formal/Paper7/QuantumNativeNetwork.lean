import Paper7.QuantumIncidenceOwners

/-! The genuine D6a bipartite network uses the emitted tensor indices
and actual numbered wires. An unused index in the opposite colour has
an isolated constant-one table and does not add edges. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit
open scoped Classical BigOperators
def halfValue (left:Bool) (t:Tensor) (s:ℕ→Bool):Word:=match left,t with
  | true,.gate ..=>tensor t s
  | false,.segment ..=>tensor t s
  | _,_=>one
theorem local_half (left:Bool) (t:Tensor) (a b:Fin m→Bool)
    (eq:∀p:Fin m,0<half left p.val t→a p=b p):halfValue left t (extend a)=halfValue left t (extend b):=by
  have ext_ (k:ℕ) (h:0<half left k t):extend a k=extend b k:=by
    by_cases valid:k<m
    · simp [extend,valid,eq ⟨k,valid⟩ h]
    · simp [extend,valid]
  cases left with
  | false=>
    cases t with
    | gate=>rfl
    | segment x y w=>
      have read (u:End) (pos:∀p,0<hit p u→0<half false p (.segment x y w)):u.read (extend a)=u.read (extend b):=by
          cases u with | boundary=>rfl | port p=>exact ext_ p (pos p (by simp [hit]))
      have lhs:=read x (fun p h=>by change 0<hit p x+hit p y;omega)
      have rhs:=read y (fun p h=>by change 0<hit p x+hit p y;omega)
      change w _ _=w _ _;rw [lhs,rhs]
  | true=>
    cases t with
    | segment=>rfl
    | gate r g=>
      have port (k:ℕ) (h:4*r≤k ∧ k<4*(r+1)):extend a k=extend b k:=ext_ _ (by change 0<gateCount k (.gate r g);rw [gate_cell,if_pos h];decide)
      have tk:token r (extend a)=token r (extend b):=by
          unfold token leftIn rightIn leftOut rightOut
          rw [port (4*r) (by omega),port (4*r+1) (by omega),port (4*r+2) (by omega),port (4*r+3) (by omega)]
      change pair g _ _=pair g _ _;rw [tk]
def native (gs:List (Gate n)) (x y:Basis n):NativeNetwork.Net ℂ where
  E:=Fin (4*stages gs)
  V:=Fin (list_ gs x y).length
  W:=Fin (list_ gs x y).length
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=endpoint gs x y true
  right:=endpoint gs x y false
  lval i s:=value (halfValue true (list_ gs x y)[i.val] (extend s))
  rval i s:=value (halfValue false (list_ gs x y)[i.val] (extend s))
  llocal i s t h:=congrArg value (local_half _ _ s t (fun e p=>h e ((located _ _ _ _ e i).mpr p)))
  rlocal i s t h:=congrArg value (local_half _ _ s t (fun e p=>h e ((located _ _ _ _ e i).mpr p)))
theorem product (v:Tensor) (s:ℕ→Bool):value (halfValue true v s)*value (halfValue false v s)=value (tensor v s):=by cases v <;>simp [halfValue]
theorem native_sum (gs:List (Gate n)) (x y:Basis n):NativeNetwork.contraction (native gs x y)=value (QuantumMarginal.numerator gs x y):=by
  rw [←original_sum];unfold NativeNetwork.contraction
  apply Finset.sum_congr
  · ext s;simp
  · intro s _
    change (∏i:Fin (list_ gs x y).length,value (halfValue true (list_ gs x y)[i.val] (extend s)))*
      (∏i:Fin (list_ gs x y).length,value (halfValue false (list_ gs x y)[i.val] (extend s)))=_
    rw [←Finset.prod_mul_distrib];simp_rw [product];rw [←List.prod_ofFn,List.ofFn_getElem_eq_map (list_ gs x y) (fun u=>value (tensor u (extend s)))];rfl
#print axioms native_sum
end Paper7.QuantumNetwork
end
