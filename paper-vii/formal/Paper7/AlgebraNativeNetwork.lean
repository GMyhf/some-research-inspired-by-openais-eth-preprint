import Paper7.AlgebraGroupDeformation
import Paper7.AlgebraTileLabeling

/-! A Boolean tensor network uses one edge bit per real wire. Both
opposite vertex tables inspect just their own incident edges, allowing
arbitrary arities and isolated vertices. Packing and ownership of
every real old endpoint are explicit. -/

namespace Paper7.NativeNetwork

open Finset NativePackets NativeDeformation NativeTiles
open scoped BigOperators

attribute [local instance] Classical.propDecidable

structure Net (R : Type) where
  E : Type
  V : Type
  W : Type
  eFinite : Fintype E
  vFinite : Fintype V
  wFinite : Fintype W
  left : E→V
  right : E→W
  lval : V→(E→Bool)→R
  rval : W→(E→Bool)→R
  llocal : ∀v x y,(∀e,left e=v → x e=y e) → lval v x=lval v y
  rlocal : ∀v x y,(∀e,right e=v → x e=y e) → rval v x=rval v y

attribute [instance] Net.eFinite Net.vFinite Net.wFinite

variable {R : Type} [CommRing R] (N : Net R)

/-- The usual table on the incident port type gives the indicated
local evaluator without any additional hypothesis on its entries. -/
def ofTables {E V W : Type} [Fintype E] [Fintype V] [Fintype W] (l:E→V) (r:E→W)
    (A : (v:V)→({e:E // l e=v}→Bool)→R) (B : (w:W)→({e:E // r e=w}→Bool)→R) : Net R where
  E := E
  V := V
  W := W
  eFinite := inferInstance
  vFinite := inferInstance
  wFinite := inferInstance
  left := l
  right := r
  lval v x := A v (fun e=>x e.val)
  rval v x := B v (fun e=>x e.val)
  llocal v _x _y h := congrArg (A v) (funext (fun e=>h e.val e.property))
  rlocal v _x _y h := congrArg (B v) (funext (fun e=>h e.val e.property))

noncomputable def contraction : R := ∑x:N.E→Bool,(∏v,N.lval v x)*∏w,N.rval w x

structure Packing {R : Type} (N : Net R) (a B : ℕ) where
  P : Layout a B
  M : Matching P
  rowWire : Row P ≃ N.E
  colWire : Col P ≃ N.E
  aligns : ∀p i,colWire ⟨p,M.mate p i⟩=rowWire ⟨p,i⟩

variable {a B d : ℕ} {N : Net R} (F : Packing N a B)

def rowBits (y : Y F.P) (e : N.E) := let p:=F.rowWire.symm e; y p.1 p.2
def colBits (x : Xbits F.P) (e : N.E) := let p:=F.colWire.symm e; x p.1 p.2

def leftValue (y : Y F.P) : R := ∏v,N.lval v (rowBits F y)
def rightValue (x : Xbits F.P) : R := ∏w,N.rval w (colBits F x)

def colEquiv : (N.E→Bool) ≃ Xbits F.P where
  toFun x := fun p j=>x (F.colWire ⟨p,j⟩)
  invFun := colBits F
  left_inv x := funext (fun e=>congrArg x (F.colWire.apply_symm_apply e))
  right_inv y := by
    funext p j
    exact congrArg (fun v:Col F.P=>y v.1 v.2) (F.colWire.symm_apply_apply ⟨p,j⟩)

theorem packing_value : edgeSum F.P F.M (leftValue F) (rightValue F)=contraction N := by
  rw [edgeSum,←(colEquiv F).sum_comp]
  apply sum_congr rfl; intro x _
  have l (e:N.E) : rowBits F (fun p i=>(colEquiv F x) p (F.M.mate p i)) e=x e := by
    change x (F.colWire ⟨(F.rowWire.symm e).1,F.M.mate _ (F.rowWire.symm e).2⟩)=x e
    rw [F.aligns,F.rowWire.apply_symm_apply]
  have r : colBits F (colEquiv F x)=x := (colEquiv F).left_inv x
  simp only [leftValue,rightValue,funext l,r]

structure Ownership (F : Packing N a B) (d : ℕ) (r : ℕ) where
  tiles : TileMap F.P d r
  rg : N.V→Fin r
  cg : N.W→Fin r
  row_in : ∀p g i,rg (N.left (F.rowWire ⟨p,tiles.rowAt p ⟨g,i⟩⟩))=g
  col_in : ∀p g i j,cg (N.right (F.colWire ⟨p,tiles.colAt p ⟨g,i,j⟩⟩))=g

variable {r : ℕ} (O : Ownership F d r)

private def emptyBits (h : Fin r) : Bits O.tiles h := ((fun _ _=>false),fun _ _ _=>false)

def rowEmbed (g : Fin r) (x : RowBits O.tiles g) : N.E→Bool :=
  rowBits F (joinR O.tiles (Function.update (emptyBits F O)
    g (x,fun _ _ _=>false)))
def colEmbed (g : Fin r) (x : ColBits O.tiles g) : N.E→Bool :=
  colBits F (joinC O.tiles (Function.update (emptyBits F O)
    g (fun _ _=>false,x)))

omit [CommRing R] in
theorem row_physical (g : Fin r) (x : RowBits O.tiles g) (p i) :
    rowEmbed F O g x (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩)=x p i := by
  let y : Y F.P := joinR O.tiles (Function.update (emptyBits F O)
    g (x,fun _ _ _=>false))
  have ev (z : Row F.P) : rowBits F y (F.rowWire z)=y z.1 z.2 :=
    congrArg (fun u:Row F.P=>y u.1 u.2) (F.rowWire.symm_apply_apply z)
  change rowBits F y (F.rowWire _)=_
  rw [ev]; simp [y,joinR_at]

omit [CommRing R] in
theorem col_physical (g : Fin r) (x : ColBits O.tiles g) (p i j) :
    colEmbed F O g x (F.colWire ⟨p,O.tiles.colAt p ⟨g,i,j⟩⟩)=x p i j := by
  let y : Xbits F.P := joinC O.tiles (Function.update (emptyBits F O)
    g (fun _ _=>false,x))
  have ev (z : Col F.P) : colBits F y (F.colWire z)=y z.1 z.2 :=
    congrArg (fun u:Col F.P=>y u.1 u.2) (F.colWire.symm_apply_apply z)
  change colBits F y (F.colWire _)=_
  rw [ev]; simp [y,joinC_at]

omit [CommRing R] in
theorem row_rep (e : N.E) : ∃p g i,e=F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩ := by
  obtain ⟨⟨p,i⟩,rfl⟩ := F.rowWire.surjective e
  obtain ⟨⟨g,j⟩,rfl⟩ := (O.tiles.rowAt p).surjective i
  exact ⟨p,g,j,rfl⟩

omit [CommRing R] in
theorem col_rep (e : N.E) : ∃p g b j,e=F.colWire ⟨p,O.tiles.colAt p ⟨g,b,j⟩⟩ := by
  obtain ⟨⟨p,i⟩,rfl⟩ := F.colWire.surjective e
  obtain ⟨⟨g,b,j⟩,rfl⟩ := (O.tiles.colAt p).surjective i
  exact ⟨p,g,b,j,rfl⟩

noncomputable def retainedRow (g:Fin r) (x:RowBits O.tiles g) := ∏v:{v:N.V // O.rg v=g},N.lval v.val (rowEmbed F O g x)
noncomputable def retainedCol (g:Fin r) (x:ColBits O.tiles g) := ∏v:{v:N.W // O.cg v=g},N.rval v.val (colEmbed F O g x)

theorem split_old_row (y : Y F.P) : leftValue F y=∏g,retainedRow F O g (splitRows O.tiles y g) := by
  rw [leftValue,←(Equiv.sigmaFiberEquiv O.rg).prod_comp (fun v=>N.lval v (rowBits F y)),Fintype.prod_sigma]
  apply prod_congr rfl; intro g _
  apply prod_congr rfl; intro v _
  apply N.llocal
  intro e he
  obtain ⟨p,k,i,rfl⟩ := row_rep F O e
  have eq : k=g := (O.row_in p k i).symm.trans ((congrArg O.rg he).trans v.property)
  subst k
  rw [row_physical]
  exact congrArg (fun v:Row F.P=>y v.1 v.2) (F.rowWire.symm_apply_apply _)

theorem split_old_col (y : Xbits F.P) : rightValue F y=∏g,retainedCol F O g (splitCols O.tiles y g) := by
  rw [rightValue,←(Equiv.sigmaFiberEquiv O.cg).prod_comp (fun v=>N.rval v (colBits F y)),Fintype.prod_sigma]
  apply prod_congr rfl; intro g _
  apply prod_congr rfl; intro v _
  apply N.rlocal
  intro e he
  obtain ⟨p,k,b,j,rfl⟩ := col_rep F O e
  have eq : k=g := (O.col_in p k b j).symm.trans ((congrArg O.cg he).trans v.property)
  subst k
  rw [col_physical]
  exact congrArg (fun v:Col F.P=>y v.1 v.2) (F.colWire.symm_apply_apply _)

#print axioms packing_value
#print axioms row_physical
#print axioms col_physical
#print axioms split_old_row
#print axioms split_old_col

end Paper7.NativeNetwork
