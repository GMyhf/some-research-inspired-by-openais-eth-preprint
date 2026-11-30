import Paper7.NativeDfsOriginTableSource

/-! The row stream uses the actual retained points in increasing
printed residue order, then increasing derivative order. Its physical
fold is exactly the original complete finite origin sum. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision NativeMesh NativeBudget NativeDfsSchedule.Point.Menu
open scoped BigOperators

abbrev Values (q:Parent):=(i:Row q.a q.u q.M)→ℕ→FinitePrecision.Word (q.p+extra q.M i.1)

def ordered (q:Parent) (x:Values q):List (Entry q):=
  (List.ofFn (fun i:Fin (listed q.a q.u).length=>
    List.ofFn (fun j:Fin (count (height q.M q.u) (order q.a q.u i))=>
      (⟨⟨order q.a q.u i,j⟩,x ⟨order q.a q.u i,j⟩⟩:Entry q)))).flatten

theorem ordered_sum (q:Parent) (x:Values q) {Z:Type*} [AddCommMonoid Z] (f:Row q.a q.u q.M→Z):
    ((ordered q x).map (fun r=>f r.row)).sum=∑i:Row q.a q.u q.M,f i:=by
  classical
  simp only [ordered,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [Fintype.sum_sigma]
  exact (order q.a q.u).sum_comp (fun t=>∑j:Fin (count (height q.M q.u) t),f ⟨t,j⟩)

theorem fold_sum {q:Parent} (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)) (j:ℕ):
    fold rs z j=z j+(rs.map (fun r=>multiplier q.B q.p (numerator r.row) (denominator r.row)*
      ((r.x j).val:FinitePrecision.Word (q.B+q.p)))).sum:=by
  induction rs generalizing z with
  | nil=>simp only [fold,List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons r rs ih=>
    change fold rs (accumulate z r) j=z j+_
    rw [ih,List.map_cons,List.sum_cons]
    unfold accumulate
    ring

theorem original_sum (q:Parent) (x:Values q) (j:ℕ):
    fold (ordered q x) (fun _=>0) j=∑i:Row q.a q.u q.M,
      multiplier q.B q.p (numerator i) (denominator i)*((x i j).val:FinitePrecision.Word (q.B+q.p)):=by
  classical
  rw [fold_sum,zero_add]
  let f:=fun i:Row q.a q.u q.M=>multiplier q.B q.p (numerator i) (denominator i)*((x i j).val:FinitePrecision.Word (q.B+q.p))
  have same:((ordered q x).map (fun r=>multiplier q.B q.p (numerator r.row) (denominator r.row)*
      ((r.x j).val:FinitePrecision.Word (q.B+q.p))))=((ordered q x).map (fun r=>f r.row)):=by
    simp only [ordered,List.map_flatten,List.map_ofFn,Function.comp_def]
    rfl
  rw [same]
  exact ordered_sum q x f

end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.original_sum
