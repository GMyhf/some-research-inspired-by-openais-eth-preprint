import Paper7.HamiltonianFactorEncoding

/-! Polynomial size of the finite factor encoding and its exact weighted
partition function. Each true factor tuple receives one admissible
variable-or-constant weight; all the remaining literal weights are one. -/
noncomputable section
namespace Paper7.HamiltonianFactor
open DefinitionalCNF TreeDescent MvPolynomial
open scoped BigOperators Classical
variable {V F A I K:Type} [Fintype V] [Fintype F] [Fintype A] [Field K] {a:ℕ}

def weights (w:F→Tuple a A→Wire K I) (b:Bit V F A a) (s:Bool):Wire K I:=
  match b with
  | .inl _=>.inr 1
  | .inr p=>if s then w p.1 p.2 else .inr 1

theorem prod_state (ports:F→Fin a→V) (w:F→Tuple a A→Wire K I) (x:V→A):
    (∏b,Wire.evalMap C X (weights w b (state ports x b)))=
      ∏f,Wire.evalMap C X (w f (x∘ports f)):=by
  rw [Fintype.prod_sum_type];simp only [state,weights,Wire.evalMap,Sum.elim_inr,map_one,
    Finset.prod_const_one,one_mul]
  rw [Fintype.prod_prod_type];apply Finset.prod_congr rfl;intro f _
  simp [apply_ite]

theorem weighted (ports:F→Fin a→V) (w:F→Tuple a A→Wire K I):
    (∑z:{z:Bit V F A a→Bool//Holds (formula ports) z},∏b,Wire.evalMap C X (weights w b (z.val b)))=
      ∑x:V→A,∏f,Wire.evalMap C X (w f (x∘ports f)):=by
  symm;apply Fintype.sum_equiv (models ports);intro x;exact (prod_state ports w x).symm

theorem all_length {J B:Type} [Fintype J] (G:J→CNF B) {h:ℕ} (small:∀j,(G j).length≤h):
    (all_ G).length≤Fintype.card J*h:=by
  have sum_:(all_ G).length=∑j,(G j).length:=by simp [all_,List.length_flatMap,Finset.sum_map_toList]
  rw [sum_];exact (Finset.sum_le_sum fun j _=>small j).trans_eq (by simp)

theorem all_total {J B:Type} [Fintype J] (G:J→CNF B) {h:ℕ} (small:∀j,PermissionDiagonalOrder.total (G j)≤h):
    PermissionDiagonalOrder.total (all_ G)≤Fintype.card J*h:=by
  have sum_ (xs:List J): PermissionDiagonalOrder.total (xs.flatMap G)=(xs.map (fun j=>PermissionDiagonalOrder.total (G j))).sum:=by
    induction xs with
    | nil=>rfl
    | cons j xs ih=>simpa [PermissionDiagonalOrder.total] using congrArg (PermissionDiagonalOrder.total (G j)+·) ih
  unfold all_;rw [sum_,Finset.sum_map_toList];exact (Finset.sum_le_sum fun j _=>small j).trans_eq (by simp)

theorem local_size {B J:Type} [Fintype J] (i:J→B):
    (single i).length≤1+(Fintype.card J)^2 ∧
      PermissionDiagonalOrder.total (single i)≤Fintype.card J+2*(Fintype.card J)^2:=by
  have one:=ExactOneCNF.clause_count (Finset.univ:Finset J)
  have two:=ExactOneCNF.positions (Finset.univ:Finset J)
  constructor
  · simpa [single,DefinitionalCNF.rename] using one
  · simpa [single,DefinitionalCNF.rename,PermissionDiagonalOrder.total,List.map_map,Function.comp_def] using two

def clauseCap (V F D a:ℕ):=V*(1+D^2)+F*(1+(D^a)^2)+F*(D^a*a)
def literalCap (V F D a:ℕ):=V*(D+2*D^2)+F*(D^a+2*(D^a)^2)+F*(D^a*a)*2

theorem size (ports:F→Fin a→V):
    (formula (A:=A) ports).length≤clauseCap (Fintype.card V) (Fintype.card F) (Fintype.card A) a ∧
    PermissionDiagonalOrder.total (formula (A:=A) ports)≤literalCap (Fintype.card V) (Fintype.card F) (Fintype.card A) a:=by
  let v:=fun x:V=>single (ys (F:=F) (A:=A) (a:=a) x)
  let f:=fun x:F=>single (ts (V:=V) (A:=A) (a:=a) x)
  let g:=fun z:F×Tuple a A×Fin a=>implication (ts z.1 z.2.1) (ys (ports z.1 z.2.2) (z.2.1 z.2.2))
  have c:=Nat.add_le_add (Nat.add_le_add (all_length v (fun x=>(local_size _).1)) (all_length f (fun x=>(local_size _).1))) (all_length g (h:=1) (fun _=>le_rfl))
  have d:=Nat.add_le_add (Nat.add_le_add (all_total v (fun x=>(local_size _).2)) (all_total f (fun x=>(local_size _).2))) (all_total g (h:=2) (fun _=>le_rfl))
  constructor
  · simpa [formula,v,f,g,clauseCap,Tuple,Nat.add_assoc] using c
  · simpa [formula,v,f,g,literalCap,Tuple,PermissionDiagonalOrder.total,Nat.add_assoc] using d

end Paper7.HamiltonianFactor
#print axioms Paper7.HamiltonianFactor.weighted
#print axioms Paper7.HamiltonianFactor.size
