import Paper7.AlgebraPermissionTransferCompute
import Paper7.AlgebraPermissionGaussianWidth

/-! Explicit integer input arrays for the public elimination: the
sample entries, identity row, normal matrix, and each column replacement.
All are defined by loops on finite counter ranges. -/
namespace Paper7.PermissionTransferTables
open Finset Matrix PermissionTransferRank PermissionTransferIndices PermissionTransferCompute
  PermissionGaussianMinors PermissionGaussianRun
open scoped BigOperators

def nrow (h:ℕ):ℕ:=(h+1)*((h+1)*(h+1))
def ncol (h:ℕ):ℕ:=(list h).length
def axes (h:ℕ):Fin (nrow h)≃Sample h:=
  finProdFinEquiv.symm.trans (.prodCongr (.refl _) finProdFinEquiv.symm)

structure Data (r c:ℕ) where
  values:Vector (Vector ℤ c) r
  identity:Vector ℤ c

def prepare (h:ℕ):Data (nrow h) (ncol h):=
  let sam:=Vector.ofFn (fun i:Fin (nrow h)=>sample (axes h i))
  let cols:=Vector.ofFn (fun j:Fin (ncol h)=>PermissionTransferIndices.get j)
  ⟨Vector.ofFn (fun i=>Vector.ofFn (fun j=>mono (sam.get i) (cols.get j))),
   Vector.ofFn (fun j=>mono eye (cols.get j))⟩

def atCell (D:Data r c) (i:Fin r) (j:Fin c):ℤ:=(D.values.get i).get j

theorem sample_cell (i:Fin (nrow h)) (j:Fin (ncol h)):
    atCell (prepare h) i j=PermissionTransferCramer.A h (axes h i) (order h j):=by
  simpa [atCell,prepare,Vector.get] using entry (axes h i) j

theorem id_cell (j:Fin (ncol h)):(prepare h).identity.get j=PermissionTransferCramer.v h (order h j):=by
  simpa [prepare,Vector.get] using target j

def gramTable (D:Data r c):Table c:=pack fun i j=>
  (List.ofFn (fun k:Fin r=>atCell D k i*atCell D k j)).sum

def replace (G:Table c) (b:Vector ℤ c) (j:Fin c):Table c:=
  pack fun i k=>if k=j then b.get i else PermissionGaussianRun.get G i k

theorem gram_value (h:ℕ):PermissionGaussianRun.get (gramTable (prepare h))=
    (PermissionTransferCramer.gram h).submatrix (order h) (order h):=by
  rw [gramTable,get_pack];ext i j
  simp only [List.sum_ofFn,sample_cell,Matrix.submatrix_apply]
  exact (axes h).sum_comp (fun s=>PermissionTransferCramer.A h s (order h i)*PermissionTransferCramer.A h s (order h j))

theorem replaced_value (h:ℕ) (j:Fin (ncol h)):
    PermissionGaussianRun.get (replace (gramTable (prepare h)) (prepare h).identity j)=
      ((PermissionTransferCramer.gram h).updateCol (order h j) (PermissionTransferCramer.v h)).submatrix (order h) (order h):=by
  rw [replace,get_pack,gram_value];ext i k
  change (if k=j then _ else _)=_
  by_cases eq:k=j
  · subst k;simp [id_cell,Matrix.submatrix_apply]
  · simp [eq,Matrix.submatrix_apply]

theorem det_table (T:Table c):(run c T 1).1=(PermissionGaussianRun.get T).det:=by
  have same:pack (PermissionGaussianRun.get T)=T:=by
    apply Vector.ext;intro i hi;apply Vector.ext;intro j hj
    simp [pack,PermissionGaussianRun.get,Vector.get]
  simpa only [same] using PermissionGaussianRun.original (PermissionGaussianRun.get T)

theorem denominator (h:ℕ):(run (ncol h) (gramTable (prepare h)) 1).1=PermissionTransferCramer.den h:=by
  rw [det_table,gram_value];exact Matrix.det_submatrix_equiv_self (order h) _

theorem cofactor (h:ℕ) (j:Fin (ncol h)):
    (run (ncol h) (replace (gramTable (prepare h)) (prepare h).identity j) 1).1=
      (PermissionTransferCramer.gram h).cramer (PermissionTransferCramer.v h) (order h j):=by
  rw [det_table,replaced_value,Matrix.cramer_apply];exact Matrix.det_submatrix_equiv_self (order h) _

#print axioms gram_value
#print axioms denominator
#print axioms cofactor
end Paper7.PermissionTransferTables
