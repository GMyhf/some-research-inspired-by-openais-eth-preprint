import Paper7.FinitePrecisionSelectedRecurrence
import Paper7.FinitePrecisionCreatedFactors

/-! Transport the original vertex marginals through the actual sparse
packing to the port of each specified child. Isolated vertices give a
scalar equal to their sole immutable entry. -/

namespace Paper7.PersistedPorts

open FinitePrecision NativePackets NativeTiles NativeNetwork ProductContraction CreatedFactors SelectedRows Finset
open scoped BigOperators

variable {p b a B d groups:ℕ} {R:Type} [CommRing R] {N:Net R}
  [DecidableEq N.E] [DecidableEq N.V] [DecidableEq N.W] (F:Packing N a B) (O:Ownership F d groups)

noncomputable def vertexScalar {J:Type} [Fintype J] [DecidableEq J] (T:(J→Bool)→Word p) (b:ℕ) : R :=
  if 0<Fintype.card J then scalar R T b else ((T (fun _=>false)).val:R)

theorem vertex_value {J:Type} [Fintype J] [DecidableEq J] (φ:TruncatedProbeMenu.Base→+*R)
    (T:(J→Bool)→Word p) (h:Valid b T) (x:J→Bool) :
    ((T x).val:R)=vertexScalar T b*∏i,(unary T b i (x i):R) := by
  classical
  by_cases pos:0<Fintype.card J
  · rw [vertexScalar,if_pos pos];exact reassemble φ T h pos x
  · have hj:Fintype.card J=0:=by omega
    letI : IsEmpty J:=Fintype.card_eq_zero_iff.mp hj
    have hx : x=(fun _=>false):=funext fun i=>isEmptyElim i
    simp [vertexScalar,hx]

abbrev RowFiber (g:Fin groups) := (v:{v:N.V // O.rg v=g}) × Ports N.left v.val
abbrev ColFiber (g:Fin groups) := (v:{v:N.W // O.cg v=g}) × Ports N.right v.val

def rowFiber (g:Fin groups) (u:ChildRows F O g) : RowFiber F O g :=
  let e:=F.rowWire ⟨u.1,O.tiles.rowAt u.1 ⟨g,u.2⟩⟩
  ⟨⟨N.left e,O.row_in ..⟩,⟨e,rfl⟩⟩

def colFiber (g:Fin groups) (u:ChildCols F O g) : ColFiber F O g :=
  let e:=F.colWire ⟨u.1,O.tiles.colAt u.1 ⟨g,u.2⟩⟩
  ⟨⟨N.right e,O.col_in ..⟩,⟨e,rfl⟩⟩

omit [CommRing R] [DecidableEq N.E] [DecidableEq N.V] [DecidableEq N.W] in
theorem row_bijective (g:Fin groups) : Function.Bijective (rowFiber F O g) := by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    have f:=F.rowWire.injective (congrArg (fun v:RowFiber F O g=>v.2.val) he)
    have eq:=congrArg Sigma.fst f
    change p=q at eq;subst q
    have e:O.tiles.rowAt p ⟨g,i⟩=O.tiles.rowAt p ⟨g,j⟩:=eq_of_heq (Sigma.mk.inj_iff.mp f).2
    exact congrArg (Sigma.mk p) (eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.rowAt p).injective e)).2)
  · rintro ⟨⟨v,hv⟩,⟨e,he⟩⟩
    obtain ⟨p,k,i,rfl⟩:=row_rep F O e
    simp only at he
    subst v
    have eq:= (O.row_in p k i).symm.trans hv
    subst k
    exact ⟨⟨p,i⟩,rfl⟩

omit [CommRing R] [DecidableEq N.E] [DecidableEq N.V] [DecidableEq N.W] in
theorem col_bijective (g:Fin groups) : Function.Bijective (colFiber F O g) := by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    have f:=F.colWire.injective (congrArg (fun v:ColFiber F O g=>v.2.val) he)
    have eq:=congrArg Sigma.fst f
    change p=q at eq;subst q
    have e:O.tiles.colAt p ⟨g,i⟩=O.tiles.colAt p ⟨g,j⟩:=eq_of_heq (Sigma.mk.inj_iff.mp f).2
    exact congrArg (Sigma.mk p) (eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.colAt p).injective e)).2)
  · rintro ⟨⟨v,hv⟩,⟨e,he⟩⟩
    obtain ⟨p,k,i,j,rfl⟩:=col_rep F O e
    simp only at he
    subst v
    have eq:= (O.col_in p k i j).symm.trans hv
    subst k
    exact ⟨⟨p,i,j⟩,rfl⟩

/-- The original creation record. Storing values as canonical integers
does not require any upward map between the word rings. -/
structure Record (N:Net R) [DecidableEq N.V] [DecidableEq N.W] (p:ℕ) where
  l : Tables N.left Bool (Word p)
  r : Tables N.right Bool (Word p)
  left : ∀v x,N.lval v x=((l v (fun e=>x e.val)).val:R)
  right : ∀v x,N.rval v x=((r v (fun e=>x e.val)).val:R)

variable (T:Record N p)

noncomputable def rScale (g:Fin groups) (b:ℕ) : R :=
  ∏v:{v:N.V // O.rg v=g},vertexScalar (T.l v.val) b

noncomputable def cScale (g:Fin groups) (b:ℕ) : R :=
  ∏v:{v:N.W // O.cg v=g},vertexScalar (T.r v.val) b

def rowUnary (g:Fin groups) (b:ℕ) (k:Fin B) (i:Fin (O.tiles.rows k g)) (x:Bool) : ℤ :=
  let v:=rowFiber F O g ⟨k,i⟩
  unary (T.l v.1.val) b v.2 x

def colUnary (g:Fin groups) (b:ℕ) (k:Fin B) (i:Cols O.tiles k g) (x:Bool) : ℤ :=
  let v:=colFiber F O g ⟨k,i⟩
  unary (T.r v.1.val) b v.2 x

theorem rows (φ:TruncatedProbeMenu.Base→+*R) (h:∀v,Valid b (T.l v)) (g:Fin groups) (x:RowBits O.tiles g) :
    retainedRow F O g x=rScale F O T g b*∏k,∏i,(rowUnary F O T g b k i (x k i):R) := by
  classical
  unfold retainedRow rScale
  simp_rw [T.left,vertex_value φ _ (h _),prod_mul_distrib]
  congr 1
  let K (v:RowFiber F O g) : R := (unary (T.l v.1.val) b v.2 (rowEmbed F O g x v.2.val):R)
  change (∏v,∏i,K ⟨v,i⟩)=_
  rw [←Fintype.prod_sigma]
  rw [←(Equiv.ofBijective _ (row_bijective F O g)).prod_comp K,Fintype.prod_sigma]
  apply prod_congr rfl;intro k _
  apply prod_congr rfl;intro i _
  change (unary _ _ _ (rowEmbed F O g x (F.rowWire ⟨k,O.tiles.rowAt k ⟨g,i⟩⟩)):R)=_
  rw [row_physical]
  rfl

theorem cols (φ:TruncatedProbeMenu.Base→+*R) (h:∀v,Valid b (T.r v)) (g:Fin groups) (x:ColBits O.tiles g) :
    retainedCol F O g x=cScale F O T g b*∏k,∏i:Cols O.tiles k g,(colUnary F O T g b k i (x k i.1 i.2):R) := by
  classical
  unfold retainedCol cScale
  simp_rw [T.right,vertex_value φ _ (h _),prod_mul_distrib]
  congr 1
  let K (v:ColFiber F O g) : R := (unary (T.r v.1.val) b v.2 (colEmbed F O g x v.2.val):R)
  change (∏v,∏i,K ⟨v,i⟩)=_
  rw [←Fintype.prod_sigma]
  rw [←(Equiv.ofBijective _ (col_bijective F O g)).prod_comp K,Fintype.prod_sigma]
  apply prod_congr rfl;intro k _
  apply prod_congr rfl;intro i _
  change (unary _ _ _ (colEmbed F O g x (F.colWire ⟨k,O.tiles.colAt k ⟨g,i⟩⟩)):R)=_
  rw [col_physical]
  rfl

#print axioms row_bijective
#print axioms col_bijective
#print axioms rows
#print axioms cols

end Paper7.PersistedPorts
