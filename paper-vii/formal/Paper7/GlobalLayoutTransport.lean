import Paper7.AlgebraNativeChild
import Paper7.AlgebraForcedHost

/-! Act on an actual Appendix D packing by a typed tensor graph
automorphism. All physical wire names move at both ends. The same
group, packet and slot coordinates have identical old tensor tables,
hence identical local child and complete numerical contractions. -/
noncomputable section
namespace Paper7.GlobalLayout.Rename
open NativeNetwork NativePackets NativeDeformation NativeTiles
open scoped BigOperators Classical
variable {R:Type} [CommRing R] {N:Net R} {a b d r:ℕ}

structure Auto (N:Net R) where
  edge:Equiv.Perm N.E
  left:Equiv.Perm N.V
  right:Equiv.Perm N.W
  left_at:∀e,N.left (edge e)=left (N.left e)
  right_at:∀e,N.right (edge e)=right (N.right e)
  ltable:∀v x,N.lval (left v) (x∘edge.symm)=N.lval v x
  rtable:∀v x,N.rval (right v) (x∘edge.symm)=N.rval v x

def packing (A:Auto N) (F:Packing N a b):Packing N a b where
  P:=F.P
  M:=F.M
  rowWire:=F.rowWire.trans A.edge
  colWire:=F.colWire.trans A.edge
  aligns p i:=congrArg A.edge (F.aligns p i)

def owner (A:Auto N) (F:Packing N a b) (O:Ownership F d r):Ownership (packing A F) d r where
  tiles:=O.tiles
  rg:=O.rg∘A.left.symm
  cg:=O.cg∘A.right.symm
  row_in p g i:=by change O.rg (A.left.symm (N.left (A.edge (F.rowWire _))))=g;rw [A.left_at,Equiv.symm_apply_apply];exact O.row_in .. 
  col_in p g i j:=by change O.cg (A.right.symm (N.right (A.edge (F.colWire _))))=g;rw [A.right_at,Equiv.symm_apply_apply];exact O.col_in ..

theorem full_tables (A:Auto N) (F:Packing N a b):
    leftValue (packing A F)=leftValue F ∧ rightValue (packing A F)=rightValue F:=by
  constructor
  · funext x;unfold leftValue;rw [←Equiv.prod_comp A.left (fun v=>N.lval v (rowBits (packing A F) x))];apply Finset.prod_congr rfl;intro v _;exact A.ltable v (rowBits F x)
  · funext x;unfold rightValue;rw [←Equiv.prod_comp A.right (fun v=>N.rval v (colBits (packing A F) x))];apply Finset.prod_congr rfl;intro v _;exact A.rtable v (colBits F x)

def sub {V:Type} (π:Equiv.Perm V) (g:V→Fin r) (j:Fin r):{v//g v=j}≃{v//g (π.symm v)=j}:=
    π.subtypeEquiv (by intro v;simp)
theorem local_tables (A:Auto N) (F:Packing N a b) (O:Ownership F d r):
    retainedRow (packing A F) (owner A F O)=retainedRow F O ∧ retainedCol (packing A F) (owner A F O)=retainedCol F O:=by
  constructor
  · funext g x;unfold retainedRow
    let f:=fun v:{v//O.rg (A.left.symm v)=g}=>N.lval v.val (rowEmbed (packing A F) (owner A F O) g x)
    calc _=∏v:{v//O.rg v=g},f (sub A.left O.rg g v):=((sub A.left O.rg g).prod_comp f).symm
         _=_:=by apply Finset.prod_congr rfl;intro v _;exact A.ltable v.val (rowEmbed F O g x)
  · funext g x;unfold retainedCol
    let f:=fun v:{v//O.cg (A.right.symm v)=g}=>N.rval v.val (colEmbed (packing A F) (owner A F O) g x)
    calc _=∏v:{v//O.cg v=g},f (sub A.right O.cg g v):=((sub A.right O.cg g).prod_comp f).symm
         _=_:=by apply Finset.prod_congr rfl;intro v _;exact A.rtable v.val (colEmbed F O g x)

theorem local_value (A:Auto N) (F:Packing N a b) (O:Ownership F d r) (g:Fin r)
    (T:Fin b→Bits O.tiles g→R) (locality:PacketLocal F O g T):
    contraction (attach (packing A F) (owner A F O) g T locality)=contraction (attach F O g T locality):=by
  rw [attached_contraction,attached_contraction,(local_tables A F O).1,(local_tables A F O).2];rfl

theorem complete (A:Auto N) (F:Packing N a b) (M:MatrixEntry F.P R):
    deformation (packing A F).P (leftValue (packing A F)) (rightValue (packing A F)) M=
      deformation F.P (leftValue F) (rightValue F) M:=by rw [(full_tables A F).1,(full_tables A F).2];rfl

omit [CommRing R] in
theorem named (F:Packing N a b) (A B:Auto N) (eq_:packing A F=packing B F):A.edge=B.edge:=by
  have w (t:Row F.P):A.edge (F.rowWire t)=B.edge (F.rowWire t):=by
    let view (G:Packing N a b) (p:Fin b) (j:ℕ):Option N.E:=if h:j<G.P.rows p then some (G.rowWire ⟨p,⟨j,h⟩⟩) else none
    have h:=congrArg (fun G=>view G t.1 t.2.val) eq_
    simpa only [view,packing,dif_pos t.2.isLt,Equiv.trans_apply,Option.some.injEq] using h
  apply Equiv.ext;intro e;simpa using w (F.rowWire.symm e)

end Paper7.GlobalLayout.Rename
#print axioms Paper7.GlobalLayout.Rename.local_value
#print axioms Paper7.GlobalLayout.Rename.named
