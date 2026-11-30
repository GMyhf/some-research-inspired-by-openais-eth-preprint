import Paper7.FourCloneMomentSubdivision

/-! Summation on the original subdivision with one distinguished
first derivative. Row elimination is valid for arbitrary unary
functions on the real incident ports. -/
noncomputable section
namespace Paper7.FourCloneMoment.DerivativeVertex
open PersistedPorts FinitePrecision NativeNetwork NativeTiles NativePackets SelectedRows PermissionUniversalRouting
  PermissionUniversalVertex PermissionUniversalSoft
open scoped BigOperators Classical
variable {R:Type} [CommRing R] {N:Net R} {a B d r:ℕ} (F:Packing N a B) (O:Ownership F d r)
def sumRow (v:N.V) (f:N.E→Bool→R):R:=
  ∑x:Edge v→Bool,N.lval v (extend v x)*∏e:Edge v,f e.val (x e)
theorem physical (g:Fin r) (f:N.E→Bool→R):
    (∑y:RowBits O.tiles g,retainedRow F O g y*
      ∏p,∏i:Fin (O.tiles.rows p g),f (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩) (y p i))=
    ∏v:Vert F O g,sumRow v.val f:=by
  classical
  rw [←(coords F O g).sum_comp];unfold sumRow;rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro y _;rw [Finset.prod_mul_distrib];congr 1
  · apply Finset.prod_congr rfl;intro v _;apply N.llocal;intro e he
    rw [extend,dif_pos he];exact embedded F O y v ⟨e,he⟩
  · let vfun (q:RowFiber F O g):R:=f q.2.val (y q.1 q.2)
    change (∏p,∏i:Fin (O.tiles.rows p g),f _ _)=∏v,∏e,vfun ⟨v,e⟩
    rw [←Fintype.prod_sigma,←(Equiv.ofBijective _ (row_bijective F O g)).prod_comp vfun,Fintype.prod_sigma]
    rfl
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool)
theorem two (v:CNF.Literal G) (f:CNF.Wire G→Bool→R):
    sumRow (N:=CNF.network G reg R σ) v f=
      f (v,true) false*f (v,false) false+f (v,true) true*f (v,false) true:=by
  let N:=CNF.network G reg R σ
  let p:=CNF.leg (R:=R) G reg σ v
  let board:=CNF.rowChart (R:=R) G reg σ v
  have old(b z:Bool):N.lval v (extend v (board (b,z)))=CNF.numeral (R:=R) (decide (b=z)):=by
    change CNF.numeral (R:=R) (decide (extend (N:=N) v (board (b,z)) (v,false)=extend (N:=N) v (board (b,z)) (v,true)))=_
    simp only [extend,dif_pos (show N.left (v,false)=v from rfl),dif_pos (show N.left (v,true)=v from rfl)];rfl
  have factors(b z:Bool):(∏e:Edge (N:=N) v,f e.val (board (b,z) e))=f (v,true) z*f (v,false) b:=by
    rw [←p.prod_comp,Fintype.prod_bool];rfl
  rw [sumRow,←board.sum_comp,Fintype.sum_prod_type]
  change (∑b:Bool,∑z:Bool,N.lval v (extend v (board (b,z)))*(∏e:Edge (N:=N) v,f e.val (board (b,z) e)))=_
  simp_rw [old,factors];rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp [CNF.numeral,add_comm]
def increment (b:Bool):R:=if b then 1 else -1
def marked (c:R) (read:CNF.Wire G→Bool) (which:CNF.Wire G) (e:CNF.Wire G) (b:Bool):R:=
  if which=e then increment b else kernel c b (read e)
theorem on_target (v:CNF.Literal G) (j:Bool) (c:R) (read:CNF.Wire G→Bool):
    sumRow (N:=CNF.network G reg R σ) v (marked G c read (v,j))=
      -1+2*(if read (v,!j) then c else 0):=by
  rw [two];cases j <;> cases h:read (v,true) <;> cases w:read (v,false) <;>
    simp [marked,increment,kernel,h,w] <;> ring
theorem unchanged (u v:CNF.Literal G) (ne:u≠v) (j:Bool) (c:R) (read:CNF.Wire G→Bool):
    sumRow (N:=CNF.network G reg R σ) v (marked G c read (u,j))=
      table (N:=CNF.network G reg R σ) v c (fun e=>read e.val):=by
  unfold table sumRow;apply Finset.sum_congr rfl;intro y _
  apply congrArg (_*·);apply Finset.prod_congr rfl;intro e _
  exact if_neg (fun eq_=>ne ((congrArg Prod.fst eq_).trans e.property))
theorem negative (v:CNF.Literal G) (j:Bool) (c:ℤ) (neg:c≤0) (read:CNF.Wire G→Bool):
    sumRow (N:=CNF.network G reg ℤ σ) v (marked G c read (v,j))<0:=by
  rw [on_target];split <;>omega
end Paper7.FourCloneMoment.DerivativeVertex
#print axioms Paper7.FourCloneMoment.DerivativeVertex.physical
#print axioms Paper7.FourCloneMoment.DerivativeVertex.negative
