import Paper7.AlgebraPermissionDiagonalVertex
import Paper7.AlgebraPermissionUniversalSoft

/-! Sum the shared selected spins and force all inactive old inputs
to zero using the actual zero column of the minus-one kernel. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionDiagonalMasked
open Finset PermissionUniversalSoft PermissionUniversalLocal PermissionUniversalWarp PermissionDiagonalVertex
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R]
  (align:(A⊕U)×Bool≃E×Bool) (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

def words:((A×Bool→Bool)×(U×Bool→Bool))≃(E×Bool→Bool) where
  toFun z q:=match align.symm q with
    | (.inl a,b)=>z.1 (a,b)
    | (.inr u,b)=>z.2 (u,b)
  invFun z:=(fun q=>z (align (.inl q.1,q.2)),fun q=>z (align (.inr q.1,q.2)))
  left_inv z:=by rcases z with ⟨x,y⟩;apply Prod.ext <;> funext q <;> simp [Equiv.symm_apply_apply]
  right_inv z:=by funext q;obtain ⟨⟨a|u,b⟩,rfl⟩:=align.surjective q <;> simp

def lift (x:A×Bool→Bool):E×Bool→Bool:=words align (x,fun _=>false)
omit [Fintype A] [Fintype U] [Fintype E] in
theorem yes (x:A×Bool→Bool) (y:U×Bool→Bool) (a:A) (b:Bool):
    words align (x,y) (align (.inl a,b))=x (a,b):=by simp [words]
omit [Fintype A] [Fintype U] [Fintype E] in
theorem no (x:A×Bool→Bool) (y:U×Bool→Bool) (u:U) (b:Bool):
    words align (x,y) (align (.inr u,b))=y (u,b):=by simp [words]

theorem exclude (y:U×Bool→Bool) (hy:y≠fun _=>false):
    (∏u:U,kernel (-1:R) (y (u,false)) false*kernel (-1:R) (y (u,true)) false)=0:=by
  obtain ⟨⟨u,b⟩,v⟩:=Function.ne_iff.mp hy
  have hit:y (u,b)=true:=by cases eq:y (u,b) <;> simp_all
  apply prod_eq_zero (mem_univ u)
  cases b
  · rw [hit];simp [kernel]
  · rw [hit];simp [kernel]

theorem rows (x:A→Bool):
    (∏v:V,port own T (-1) (inputs align x) v)=∑z:A×Bool→Bool,weights own T (lift align z)*
      ∏a:A,kernel (-1:R) (z (a,false)) (x a)*kernel (-1:R) (z (a,true)) (x a):=by
  let y:A⊕U→Bool:=Sum.elim x (fun _=>false)
  have h:=all_rows own T align (-1:R) y
  change (∏v,port own T (-1) (fun q=>y (align.symm q).1) v)=_
  rw [h,←(words align).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro z _
  rw [sum_eq_single (fun _=>false)]
  · rw [Fintype.prod_sum_type]
    simp only [yes,no,y,Sum.elim_inl,Sum.elim_inr]
    simp [kernel,lift]
  · intro v _ hv;rw [Fintype.prod_sum_type]
    simp only [yes,no,y,Sum.elim_inl,Sum.elim_inr,exclude v hv,mul_zero]
  · simp

theorem contract:
    (∑x:A→Bool,∏v:V,port own T (-1) (inputs align x) v)=
      soft (fun z=>weights own T (lift align z)) (edge (-1:R)):=by
  simp_rw [rows];rw [sum_comm,←shared]
  apply sum_congr rfl;intro z _;rw [mul_sum]

#print axioms rows
#print axioms contract
end Paper7.PermissionDiagonalMasked
