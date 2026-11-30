import Paper7.AlgebraPermissionUniversalRouting

/-! Local elimination of all true retained row ports on the weighted
grid. Old row tables are evaluated at their original incident wires.
No hypothesis on the factorization of those tables is used. -/
namespace Paper7.PermissionUniversalVertex
open Finset FinitePrecision NativeNetwork NativePackets NativeTiles NativeCauchy SelectedRows SelectedPacket ModeLabels
  SubdivisionSpin ZeroMode PersistedPorts PermissionUniversalRouting PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {R:Type} [CommRing R] {N:Net R} {a B d r n:ℕ} (F:Packing N a B) (O:Ownership F d r)

abbrev Vert (g:Fin r):={v:N.V // O.rg v=g}
abbrev Edge (v:N.V):={e:N.E // N.left e=v}

noncomputable def coords (g:Fin r):((v:Vert F O g)→Edge v.val→Bool) ≃ RowBits O.tiles g where
  toFun x p i:=let q:=rowFiber F O g ⟨p,i⟩;x q.1 q.2
  invFun y v e:=let q:=(Equiv.ofBijective _ (row_bijective F O g)).symm ⟨v,e⟩;y q.1 q.2
  left_inv x:=by
    funext v e;exact congrArg (fun q:RowFiber F O g=>x q.1 q.2) ((Equiv.ofBijective _ (row_bijective F O g)).apply_symm_apply ⟨v,e⟩)
  right_inv y:=by
    funext p i;exact congrArg (fun q:ChildRows F O g=>y q.1 q.2) ((Equiv.ofBijective _ (row_bijective F O g)).symm_apply_apply ⟨p,i⟩)

noncomputable def extend (v:N.V) (y:Edge v→Bool) (e:N.E):Bool:=if he:N.left e=v then y ⟨e,he⟩ else false

omit [CommRing R] in
theorem embedded {g:Fin r} (x:(v:Vert F O g)→Edge v.val→Bool) (v:Vert F O g) (e:Edge v.val):
    rowEmbed F O g (coords F O g x) e.val=x v e:=by
  obtain ⟨q,he⟩:=(row_bijective F O g).surjective ⟨v,e⟩
  have wire:=congrArg (fun u:RowFiber F O g=>u.2.val) he
  change F.rowWire ⟨q.1,O.tiles.rowAt q.1 ⟨g,q.2⟩⟩=e.val at wire
  rw [←wire,row_physical];exact congrArg (fun u:RowFiber F O g=>x u.1 u.2) he

noncomputable def table (v:N.V) (c:R) (read:Edge v→Bool):R:=
  ∑b:Edge v→Bool,N.lval v (extend v b)*∏e:Edge v,kernel c (b e) (read e)

theorem product (g:Fin r) (t:Word (a+1)) (c:R) (x:ColBits O.tiles g):
    (∑y:RowBits O.tiles g,retainedRow F O g y*factors O.tiles t c g y x)=
    ∏v:Vert F O g,table v.val c (fun e=>rowEmbed F O g (route O.tiles t g x) e.val):=by
  classical
  rw [←(coords F O g).sum_comp]
  unfold table
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro y _;rw [prod_mul_distrib]
  congr 1
  · apply prod_congr rfl;intro v _;apply N.llocal;intro e he
    rw [extend,dif_pos he];exact embedded F O y v ⟨e,he⟩
  · let vfun (q:RowFiber F O g):R:=kernel c (y q.1 q.2) (rowEmbed F O g (route O.tiles t g x) q.2.val)
    change factors O.tiles t c g (coords F O g y) x=(∏v,∏e,vfun ⟨v,e⟩)
    rw [←Fintype.prod_sigma,←(Equiv.ofBijective _ (row_bijective F O g)).prod_comp vfun,Fintype.prod_sigma]
    apply prod_congr rfl;intro p _;apply prod_congr rfl;intro i _
    change kernel c _ _=kernel c _ (rowEmbed F O g (route O.tiles t g x) (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩))
    rw [row_physical];rfl

theorem physical (D:Binary N) (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z c:R)
    (matrix:Matched (weights F.P t z) t c) (lab:Printed O.tiles s) (g:Fin r):
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
    ∑x:Owned F O g→Bool,∏v:Vert F O g,table v.val c (fun e=>rowEmbed F O g
      (route O.tiles t g (assign F O D (fun q=>x q.1))) e.val):=by
  rw [actual s small t z c F O D matrix lab];exact sum_congr rfl (fun _ _=>product F O g t c _)

#print axioms product
#print axioms physical
end Paper7.PermissionUniversalVertex
