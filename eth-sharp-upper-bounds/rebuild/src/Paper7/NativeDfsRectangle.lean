import Paper7.NativeDfsBankBounds

/-! The row-major scan uses every packet/tile position. Counting
these positions directly also pays for testing padded or unused
tiles; the group index is not an independent enumeration axis. -/
namespace Paper7.NativeDfsBudget.Rectangle
open scoped BigOperators
open NativeModeCount Bank

def label {C n:ℕ} (i:Fin (C*n)):ℕ:=(finProdFinEquiv.symm i).2.val+1
def weights (C n:ℕ):List ℕ:=List.ofFn (@label C n)
theorem length_weights (C n:ℕ):(weights C n).length=C*n:=List.length_ofFn
theorem labeled {c:Fin C} {j:Fin n}:label (finProdFinEquiv (c,j))=j.val+1:=by
  simp only [label,Equiv.symm_apply_apply]
theorem flat {c:Fin C} {j:Fin n}:(finProdFinEquiv (c,j)).val=j.val+n*c.val:=rfl

theorem bound (C n:ℕ) (w:ℕ) (inside:w∈weights C n):w≤n:=by
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp inside
  exact (finProdFinEquiv.symm i).2.isLt

theorem stored (C n q a:ℕ):data q (weights C n) a ↔
    ∃c<C,∃j<n,a=weightsAt q (j+n*c) (j+1):=by
  constructor
  · rintro ⟨i,w,read_,addr⟩
    obtain ⟨hi,ew⟩:=List.getElem?_eq_some_iff.mp read_
    have h:i<C*n:=by rwa [length_weights] at hi
    let i':Fin (C*n):=⟨i,h⟩
    let P:=finProdFinEquiv.symm i'
    have loc:finProdFinEquiv P=i':=finProdFinEquiv.apply_symm_apply _
    have wi:w=P.2.val+1:=by simpa only [weights,List.getElem_ofFn] using ew.symm
    refine ⟨P.1.val,P.1.isLt,P.2.val,P.2.isLt,?_⟩
    rw [addr,wi];exact congrArg (fun k=>weightsAt q k _) (congrArg Fin.val loc).symm
  · rintro ⟨c,hc,j,hj,rfl⟩
    let i:=finProdFinEquiv ((⟨c,hc⟩:Fin C),(⟨j,hj⟩:Fin n))
    refine ⟨i.val,j+1,List.getElem?_eq_some_iff.mpr ⟨by rw [length_weights];exact i.isLt,?_⟩,rfl⟩
    simpa only [weights,List.getElem_ofFn] using (labeled (c:=(⟨c,hc⟩:Fin C)) (j:=(⟨j,hj⟩:Fin n)))

theorem ofFn_cost (f g:Fin z→ℕ):cost (List.ofFn f) (List.ofFn g)=∑i,f i*g i:=by
  induction z with
  | zero=>simp [cost]
  | succ z ih=>simp only [List.ofFn_succ,cost,Fin.sum_univ_succ,ih]

def bits (C n:ℕ) (xs:List ℕ) (len:xs.length=C*n):Fin C→Fin n→ℕ:=
  fun c j=>xs[(finProdFinEquiv (c,j)).val]'(by rw [len];exact (finProdFinEquiv (c,j)).isLt)

theorem recovered {C n:ℕ} (xs:List ℕ) (len:xs.length=C*n):
    List.ofFn (fun i:Fin (C*n)=>bits C n xs len (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)=xs:=by
  apply List.ext_getElem
  · simp [len]
  · intro i hi _
    let p:Fin (C*n):=⟨i,by simpa only [List.length_ofFn] using hi⟩
    have key:finProdFinEquiv (finProdFinEquiv.symm p)=p:=finProdFinEquiv.apply_symm_apply p
    simp only [List.getElem_ofFn,bits]
    exact getElem_congr_idx (c:=xs) (congrArg Fin.val key)

theorem weighted {C n:ℕ} (xs:List ℕ) (len:xs.length=C*n):
    cost (weights C n) xs=∑c:Fin C,∑j:Fin n,(j.val+1)*bits C n xs len c j:=by
  let f:=bits C n xs len
  let D:=fun p:Fin C×Fin n=>(p.2.val+1)*f p.1 p.2
  calc
    _=cost (weights C n) (List.ofFn (fun i:Fin (C*n)=>f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)):=by rw [recovered xs len]
    _=∑i:Fin (C*n),D (finProdFinEquiv.symm i):=ofFn_cost _ _
    _=∑p:Fin C×Fin n,D p:=finProdFinEquiv.symm.sum_comp D
    _=_:=Fintype.sum_prod_type D

end Paper7.NativeDfsBudget.Rectangle
#print axioms Paper7.NativeDfsBudget.Rectangle.stored
#print axioms Paper7.NativeDfsBudget.Rectangle.weighted
