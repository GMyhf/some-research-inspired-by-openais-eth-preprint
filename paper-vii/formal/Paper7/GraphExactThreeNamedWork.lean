import Paper7.GraphExactThreeEdgeOrder
import Paper7.PermissionOrderedCloneDegrees

/-! List comparison and access counts for the support and chronological clone
names. The rank and previous-owner scans stop at their first actual hit. -/
namespace Paper7.GraphExactThree.NumberWork
open DefinitionalCNF PermissionDiagonalOrder PermissionOrderedClonePaths PermissionOrderedCloneFormula
open scoped BigOperators
structure Run (α:Type) where
  value:α
  work:ℕ

def rankScan {α:Type} [DecidableEq α] (x:α):List α→Run ℕ
  | []=>⟨0,1⟩
  | y::ys=>if x=y then ⟨0,1⟩ else
      let r:=rankScan x ys
      ⟨r.value+1,r.work+1⟩

theorem rankScan_spec {α:Type} [DecidableEq α] (x:α) (l:List α):
    (rankScan x l).value=@List.idxOf _ instBEqOfDecidableEq x l ∧ (rankScan x l).work≤l.length+1:=by
  induction l with
  | nil=>simp [rankScan]
  | cons y l ih=>
    by_cases eq:x=y
    · subst y;simp [rankScan]
    · simp [rankScan,eq,Ne.symm eq,ih.1]
      omega

def adjacency {N:ℕ} (G:Fin N→Fin N→Bool) (x:Fin N):List (Fin N)→Run (List (PermanentEncoding.Edge G))
  | []=>⟨[],1⟩
  | y::ys=>let r:=adjacency G x ys
           if h:G x y=true then ⟨⟨(x,y),h⟩::r.value,r.work+1⟩ else ⟨r.value,r.work+1⟩

theorem adjacency_spec {N:ℕ} (G:Fin N→Fin N→Bool) (x:Fin N) (l:List (Fin N)):
    (adjacency G x l).value=l.filterMap (fun y=>if h:G x y=true then some ⟨(x,y),h⟩ else none) ∧
    (adjacency G x l).work=l.length+1:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons y l ih=>by_cases h:G x y=true <;> simp [adjacency,h,ih.1,ih.2]

def scanRows {N:ℕ} (G:Fin N→Fin N→Bool):List (Fin N)→Run (List (PermanentEncoding.Edge G))
  | []=>⟨[],1⟩
  | x::xs=>let a:=adjacency G x (List.finRange N);let b:=scanRows G xs
           ⟨a.value++b.value,a.work+a.value.length+b.work+1⟩
theorem scanRows_spec {N:ℕ} (G:Fin N→Fin N→Bool) (l:List (Fin N)):
    (scanRows G l).value=l.flatMap (GraphEdgeLists.out G) ∧ (scanRows G l).work≤l.length*(2*N+2)+1:=by
  induction l with
  | nil=>exact ⟨rfl,by simp [scanRows]⟩
  | cons x l ih=>
    obtain ⟨a,b⟩:=adjacency_spec G x (List.finRange N)
    have le_:=List.length_filterMap_le (fun y=>if h:G x y=true then some (⟨(x,y),h⟩:PermanentEncoding.Edge G) else none) (List.finRange N)
    rw [List.length_finRange] at b le_
    refine ⟨by simp [scanRows,a,ih.1,GraphEdgeLists.out],?_⟩
    change (adjacency G x (List.finRange N)).work+(adjacency G x (List.finRange N)).value.length+(scanRows G l).work+1≤(l.length+1)*(2*N+2)+1
    rw [a,b,Nat.add_mul,Nat.one_mul]
    omega

def get {α:Type} : (xs:List α)→Fin xs.length→Run α
  | [],i=>Fin.elim0 i
  | x::xs,i=>Fin.cases ⟨x,1⟩ (fun j=>let z:=get xs j;⟨z.value,z.work+1⟩) i

theorem get_spec {α:Type} (xs:List α) (i:Fin xs.length):
    (get xs i).value=xs.get i ∧ (get xs i).work=i.val+1:=by
  induction xs with
  | nil=>exact i.elim0
  | cons x xs ih=>cases i using Fin.cases with
    | zero=>exact ⟨rfl,rfl⟩
    | succ i=>exact ⟨(ih i).1,congrArg (·+1) (ih i).2⟩

def previous {n:ℕ} (owners:List (Fin n)) (v:Fin n):ℕ→Run (Site n owners.length)
  | 0=>⟨anchor v,1⟩
  | j+1=>if h:j<owners.length then
      let u:=get owners ⟨j,h⟩
      if u.value=v then ⟨leaf ⟨j,h⟩,u.work+2⟩ else
        let z:=previous owners v j
        ⟨z.value,z.work+u.work+2⟩
    else let z:=previous owners v j;⟨z.value,z.work+1⟩

theorem previous_spec {n:ℕ} (owners:List (Fin n)) (v:Fin n) (j:ℕ):
    (previous owners v j).value=tip owners.get v j ∧ (previous owners v j).work≤1+j*(owners.length+2):=by
  induction j with
  | zero=>exact ⟨rfl,by simp [previous]⟩
  | succ j ih=>
    by_cases h:j<owners.length
    · have u:=get_spec owners ⟨j,h⟩
      by_cases own:owners.get ⟨j,h⟩=v <;> simp only [previous,dif_pos h,u.1,u.2,tip,own,
        if_true,if_false,ih.1,true_and,Nat.succ_mul] <;> omega
    · simp only [previous,dif_neg h,tip,ih.1,true_and,Nat.succ_mul];omega

def collect {α:Type} (m:ℕ) (f:Fin m→Run α):Run (List α):=
  ⟨List.ofFn (fun i=>(f i).value),∑i,((f i).work+1)⟩

theorem collect_cost {α:Type} (m c:ℕ) (f:Fin m→Run α) (bound:∀i,(f i).work≤c):
    (collect m f).work≤m*(c+1):=by
  change (∑i:Fin m,((f i).work+1))≤_
  calc
    _ ≤ ∑_i:Fin m,(c+1) := Finset.sum_le_sum (fun i _=>Nat.add_le_add_right (bound i) 1)
    _ = _ := by simp

def edgeList {N:ℕ} (G:Fin N→Fin N→Bool):=scanRows G (List.finRange N)
theorem edges {N:ℕ} (G:Fin N→Fin N→Bool):
    (edgeList G).value=GraphEdgeLists.all G ∧ (edgeList G).work≤N*(2*N+2)+1:=by
  simpa [edgeList,GraphEdgeLists.all] using scanRows_spec G (List.finRange N)

end Paper7.GraphExactThree.NumberWork
#print axioms Paper7.GraphExactThree.NumberWork.edges
#print axioms Paper7.GraphExactThree.NumberWork.previous_spec
