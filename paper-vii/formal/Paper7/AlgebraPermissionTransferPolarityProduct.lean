import Paper7.AlgebraPermissionTransferPolarityScan
import Paper7.AlgebraPermissionTransferGramOriginal
import Paper7.AlgebraPermissionExposedProbe

/-! The pin list of the full probe can be traversed once in any
fixed physical order. Its group partition neither duplicates nor
drops a factor; both signs in its finite-product unit are actual bits. -/
namespace Paper7.PermissionTransferPolarityProduct
open Finset FinitePrecision PermissionTransferPolarityScan
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

noncomputable def atom (p:ℕ) (s:Bool):(Word p)ˣ:=if s then -1 else PermissionExposedWord.unit p 0 1
noncomputable def total (p:ℕ) (bits:ℕ→Bool) (n:ℕ):(Word p)ˣ:=((List.range n).map fun i=>atom p (bits i)).prod
theorem single (p:ℕ) (s:Bool):(if s then (-1:Word p) else PermissionTransferOddInverse.value_ p p)=((atom p s)⁻¹:(Word p)ˣ):=by
  cases s <;> simp [atom,PermissionTransferOddInverse.inverse]

theorem fold_ (p:ℕ) (x:Word p) (bs:ℕ→Bool) (n:ℕ):
    fold x (-1) (PermissionTransferOddInverse.value_ p p) bs n=x*((total p bs n)⁻¹:(Word p)ˣ):=by
  induction n with
  | zero=>simp [PermissionTransferPolarityScan.fold,total]
  | succ n ih=>
    rw [PermissionTransferPolarityScan.fold,ih,single]
    have eq:total p bs (n+1)=total p bs n*atom p (bs n):=by simp [total,List.range_succ]
    rw [eq,mul_inv_rev,Units.val_mul];ring

theorem reordered {A:Type} [Fintype A] (p n:ℕ) (bits:ℕ→Bool) (pol:A→Bool) (order:Fin n≃A)
    (read:∀i:Fin n,bits i=pol (order i)):
    total p bits n=∏u:A,atom p (pol u):=by
  rw [total,PermissionTransferGramOriginal.list_,List.prod_ofFn]
  calc
    ∏i:Fin n,atom p (bits i)=∏i:Fin n,atom p (pol (order i)):=by apply prod_congr rfl;intro i _;rw [read]
    _=∏u:A,atom p (pol u):=order.prod_comp (fun u=>atom p (pol u))

theorem group_ {A:Type} [Fintype A] (p:ℕ) (pol:A→Bool):
    (∏i:A,atom p (pol i))=PermissionExposedWord.unit p
      #(univ.filter fun i=>pol i=true) #(univ.filter fun i=>pol i≠true):=by
  simp only [atom,prod_ite,prod_const,PermissionExposedWord.unit,pow_zero,one_mul,pow_one]

theorem partition {A G:Type} [Fintype A] [Fintype G] (p:ℕ) (pol:A→Bool) (group:A→G):
    (∏g:G,PermissionExposedWord.unit p #(univ.filter fun i:{a // group a=g}=>pol i.val=true)
        #(univ.filter fun i:{a // group a=g}=>pol i.val≠true))=∏i:A,atom p (pol i):=by
  simp_rw [←group_]
  let e:=Equiv.sigmaFiberEquiv group
  rw [←e.prod_comp (fun i=>atom p (pol i)),Fintype.prod_sigma]
  rfl

#print axioms fold_
#print axioms partition
end Paper7.PermissionTransferPolarityProduct
