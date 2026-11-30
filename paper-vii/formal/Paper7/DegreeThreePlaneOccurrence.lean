import Paper7.DegreeThreePlaneSchedule
import Paper7.DegreeThreeConstraintModels

/-! Bare occurrence data determine the entire processed crossing graph.
The two banks occur in opposite cyclic directions: variable occurrences
are ordered by variable then literal address, and the clause bank is
ordered by decreasing literal address. No crossing or tour certificate
is supplied to the construction. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence
open scoped Classical
variable {n m:ℕ}
abbrev Label (n m:ℕ):=Wired.Pair (Base.Label n m)
def address (p:Label n m):ℕ:=
  match p.val.2 with
  | .inl _=>0
  | .inr (c,j)=>3*c.val+j.val
def origin (p:Label n m):ℕ:=
  match p.val.1 with
  | .inl v=>m*3*v.val+address p
  | .inr _=>0
def target (p:Label n m):ℕ:=m*3-(address p+1)
def route (T:ExactTable n m):List (Label n m):=(T.pairs.mergeSort (fun a b=>decide (origin a≤origin b))).reverse
theorem perm (T:ExactTable n m):(route T).Perm T.pairs:=(List.reverse_perm _).trans (List.mergeSort_perm _ _)
theorem length_ (T:ExactTable n m):(route T).length=3*m:=(perm T).length_eq.trans (by simp [ExactTable.pairs,Nat.mul_comm])
theorem source_order (T:ExactTable n m):
    (route T).reverse.Pairwise (fun a b=>origin a≤origin b):=by
  rw [route,List.reverse_reverse]
  let prec:=fun a b:Label n m=>decide (origin a≤origin b)
  have trans_:∀a b c,prec a b=true→prec b c=true→prec a c=true:=by
    intro a b c e f;exact decide_eq_true (le_trans (of_decide_eq_true e) (of_decide_eq_true f))
  have total_:∀a b,(prec a b || prec b a)=true:=by
    intro a b;rcases le_total (origin a) (origin b) with h|h <;>simp [prec,h]
  exact (List.sorted_mergeSort trans_ total_ _).imp (fun h=>of_decide_eq_true h)

def crossed (T:ExactTable n m):Growing.State (Base.wired n m) (route T):=Schedule.build _ target _
def reorder (T:ExactTable n m):(Base.wired n m).Solutions T.pairs≃(Base.wired n m).Solutions (route T) where
  toFun z:=⟨z.val,fun p hp=>z.property p ((perm T).mem_iff.mp hp)⟩
  invFun z:=⟨z.val,fun p hp=>z.property p ((perm T).mem_iff.mpr hp)⟩
  left_inv _:=rfl
  right_inv _:=rfl
def original (T:ExactTable n m):T.Models≃(crossed T).net.G.Tour:=
  T.choicesEquiv.trans (T.constraintsEquiv.trans ((reorder T).trans (crossed T).eq))

theorem size (T:ExactTable n m):Fintype.card (crossed T).net.V=
    2*n+12*m+3+40*Schedule.inversionCount target (route T)+8*(3*m):=by
  have recurrence:=Schedule.vertices (Base.wired n m) target (route T)
  have base:Fintype.card (Base.wired n m).V=2*n+12*m+3:=by
    change Fintype.card (Base.Vertex n m)=_;simp;omega
  exact recurrence.trans (by rw [base,length_])

theorem bound (T:ExactTable n m):Fintype.card (crossed T).net.V≤2*n+12*m+3+20*(3*m)^2+8*(3*m):=by
  rw [size]
  have h:=Schedule.quadratic target (route T)
  rw [length_] at h
  omega
end Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence.original
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence.bound
