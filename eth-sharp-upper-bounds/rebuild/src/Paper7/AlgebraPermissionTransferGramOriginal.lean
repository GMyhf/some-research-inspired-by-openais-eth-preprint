import Paper7.AlgebraPermissionTransferGramBatch
import Paper7.AlgebraPermissionTransferSolver

/-! The physical matrix and its Cramer columns are exactly the
original public integer tables in their actual executable indexing.
Their common height is computed by a polynomial in h alone. -/
namespace Paper7.PermissionTransferGramOriginal
open PermissionTransferTables PermissionTransferSolver PermissionGaussianMinors
  PermissionTransferCramer PermissionTransferIndices PermissionTransferCoefficientHeight
  PermissionGaussianRun FinitePrecision

 def row_ (h i j:ℕ):ℤ:=if hi:i<nrow h then if hj:j<ncol h then atCell (prepare h) ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
def target (h i:ℕ):ℤ:=if hi:i<ncol h then (prepare h).identity.get ⟨i,hi⟩ else 0

theorem row_fin (i:Fin (nrow h)) (j:Fin (ncol h)):row_ h i j=atCell (prepare h) i j:=by simp [row_,i.isLt,j.isLt]
theorem vector_fin (i:Fin (ncol h)):target h i=(prepare h).identity.get i:=by simp [target,i.isLt]
theorem list_ (n:ℕ) (f:ℕ→α):(List.range n).map f=List.ofFn (fun i:Fin n=>f i):=by
  apply List.ext_getElem
  · simp
  · intro i _ _;simp

def system (h j:ℕ):ZSquare (ncol h):=PermissionTransferGramDet.matrix (nrow h) (ncol h) j (row_ h) (target h)

theorem regular (h:ℕ):system h (ncol h)=PermissionGaussianRun.get (gramTable (prepare h)):=by
  rw [gramTable,get_pack];ext i k
  change (if k.val=ncol h then _ else _)=_
  rw [if_neg (Nat.ne_of_lt k.isLt),list_]
  simp only [row_fin]

theorem changed (h:ℕ) (j:Fin (ncol h)):
    system h j=PermissionGaussianRun.get (replace (gramTable (prepare h)) (prepare h).identity j):=by
  rw [replace,get_pack];ext i k
  change (if k.val=j.val then _ else _)=(if k=j then _ else _)
  by_cases eq:k=j
  · subst k;simp [vector_fin]
  · have ne:k.val≠j.val:=fun v=>eq (Fin.ext v)
    rw [if_neg ne,if_neg eq,gramTable,get_pack,list_];simp only [row_fin]

def budget (h:ℕ):=nrow h+2*((4+36*h)*h)

theorem room (h:ℕ):gramBits h≤budget h:=by
  have card:Fintype.card (PermissionTransferRank.Sample h)=nrow h:=
    (Fintype.card_congr (axes h)).symm.trans (Fintype.card_fin _)
  have cap:Nat.clog 2 (nrow h)≤nrow h:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le
  simpa only [gramBits,card,budget,inputBits,PermissionTransferHeight.bits] using Nat.add_le_add_right cap (2*((4+36*h)*h))

theorem height (h:ℕ) (j:Fin (ncol h+1)):Height (system h j) (budget h):=by
  have bound:(2:ℤ)^gramBits h≤2^budget h:=pow_le_pow_right₀ (by norm_num) (room h)
  intro u v
  by_cases small:j.val<ncol h
  · let z:Fin (ncol h):=⟨j.val,small⟩
    have eq:=changed h z;change |system h z u v|≤_
    rw [eq,replaced_value];exact (replaceEntry _ _ _).trans bound
  · have last_:j.val=ncol h:=by have:=j.isLt;omega
    rw [last_,regular,gram_value];exact (gramEntry _ _).trans bound

theorem denominator (h:ℕ):(system h (ncol h)).det=PermissionTransferCramer.den h:=by
  rw [regular,←det_table];exact PermissionTransferTables.denominator h

theorem cofactor (h:ℕ) (j:Fin (ncol h)):(system h j).det=(gram h).cramer (v h) (order h j):=by
  rw [changed,←det_table];exact PermissionTransferTables.cofactor h j

#print axioms regular
#print axioms changed
#print axioms height
#print axioms cofactor
end Paper7.PermissionTransferGramOriginal
