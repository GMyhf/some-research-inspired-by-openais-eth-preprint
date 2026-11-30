import Paper7.FourCloneMomentLenses

/-! Finite uniform counting on the actual private coin tape produces
the graph-only (A,S,B) distribution, also for paired exterior pins
that share the A symbol. -/
noncomputable section
namespace Paper7.FourCloneMoment.Dice
open Symbols MainAverage LocalLaw
open scoped Classical BigOperators
abbrev Private:=Offset×(S×Offset)
abbrev Outcomes:=S×Private
def seen (z:Outcomes):S:=row z.1 z.2.1
def own (z:Outcomes):S:=clone (seen z) z.2.2.1 z.2.2.2
theorem image {X T:Type} [Fintype X] [Fintype T] [DecidableEq T] (f:X→T) (h:T→ℚ):
    mean (fun x=>h (f x))=∑j,mean (fun x=>indicator (f x=j))*h j:=by
  have point(x:X):h (f x)=∑j,indicator (f x=j)*h j:=by
    rw [Finset.sum_eq_single (f x)]
    · simp [indicator]
    · intro j _ ne;simp [indicator,Ne.symm ne]
    · simp
  calc _=mean (fun x:X=>∑j,indicator (f x=j)*h j):=congrArg mean (funext point)
       _=_:=by rw [mean_sum];apply Finset.sum_congr rfl;intro j _;unfold mean;rw [←Finset.sum_mul];ring
theorem joint (f:S→S→S→ℚ):mean (fun z:Outcomes=>f z.1 (seen z) (own z))=
    ∑a,∑s,∑b,atom a s b*f a s b:=by
  let eval_:=fun (a:S) (d:Offset) (v:S×Offset)=>f a (row a d) (clone (row a d) v.1 v.2)
  change mean (fun z:Outcomes=>eval_ z.1 z.2.1 z.2.2)=_
  rw [product_mean (fun a (u:Private)=>eval_ a u.1 u.2)]
  have inner(a:S):mean (fun u:Private=>eval_ a u.1 u.2)=mean (fun d:Offset=>mean (eval_ a d)):=product_mean (eval_ a)
  simp_rw [inner]
  have local_ (a:S) (d:Offset):mean (eval_ a d)=∑b,cloneLaw (row a d) b*f a (row a d) b:=by
    rw [image (fun z:S×Offset=>clone (row a d) z.1 z.2) (f a (row a d))];simp_rw [clone_law]
  simp_rw [local_]
  have rows(a:S):mean (fun d:Offset=>∑b,cloneLaw (row a d) b*f a (row a d) b)=
      ∑s,rowLaw a s*∑b,cloneLaw s b*f a s b:=by
    rw [image (row a) (fun s=>∑b,cloneLaw s b*f a s b)]
    exact Finset.sum_congr rfl (fun s _=>congrArg (·*_) (offset a s))
  simp_rw [rows];unfold mean;rw [Fintype.card_fin,Finset.sum_div]
  apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_div]
  apply Finset.sum_congr rfl;intro s _;rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro b _;unfold atom;norm_num;ring
theorem pin (a s:S):mean (fun z:Outcomes=>indicator (seen z=s ∧ z.1=a))=if s=a then 0 else 1/(64*63):=by
  rw [joint (fun α r _=>indicator (r=s ∧ α=a)),←pin_cell]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single s]
    · simp [indicator]
    · intro i _ ne;simp [indicator,ne]
    · simp
  · intro i _ ne;simp [indicator,ne]
  · simp
theorem paired (s b:S):mean (fun z:Outcomes=>indicator (seen z=s ∧ own z=b))=if s=b then 2/64^2 else 62/(64^2*63):=by
  rw [joint (fun _ r β=>indicator (r=s ∧ β=b)),←paired_cell]
  apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_eq_single s]
  · simp [indicator]
  · intro i _ ne;simp [indicator,ne]
  · simp
theorem equal_pair (r c:S):
    mean (fun z:Outcomes=>indicator (seen z=r ∧ z.1=c))+mean (fun z:Outcomes=>indicator (seen z=r ∧ own z=c))=2/64^2:=by
  rw [pin,paired,←pin_cell,←paired_cell];exact both_cells r c
theorem clone_symbol (b:S):mean (fun z:Outcomes=>indicator (own z=b))=1/64:=by
  rw [joint (fun _ _ β=>indicator (β=b))]
  simp only [indicator,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm];exact each_symbol.2.2 b
end Paper7.FourCloneMoment.Dice
#print axioms Paper7.FourCloneMoment.Dice.joint
#print axioms Paper7.FourCloneMoment.Dice.equal_pair
