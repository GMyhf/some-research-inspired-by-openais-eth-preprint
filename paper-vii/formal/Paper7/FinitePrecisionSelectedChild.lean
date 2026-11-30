import Paper7.FinitePrecisionPersistedPorts

/-! Numeric acquisition of a specified real root child. Its creation-time
marginals are read on the physical retained edges, and its sum factors
into independent enumerations of the individual packet bit masks. -/

namespace Paper7.SelectedChild

open FinitePrecision NativePackets NativeTiles NativeNetwork ProductContraction CreatedFactors
  ModeLabels SelectedRows SelectedPacket PersistedPorts Finset
open scoped BigOperators

variable {a B d groups n p b:ℕ} {R:Type} [CommRing R] {N:Net R}
  [DecidableEq N.E] [DecidableEq N.V] [DecidableEq N.W]
  (F:Packing N a B) (O:Ownership F d groups) (T:Record N p)
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

def byPacket {G:Layout a B} (L:TileMap G d groups) (g:Fin groups) :
    Bits L g ≃ ((k:Fin B)→PBits L k g) where
  toFun X:=fun k=>packetBits L g X k
  invFun w:=(fun k i=>(w k).1 i,fun k r j=>(w k).2 ⟨r,j⟩)
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def get (β:Address s d n) (g:Fin groups) (b:ℕ) : R :=
  (rScale F O T g b*cScale F O T g b)*∏k,∑w:PBits O.tiles k g,
    ((∏i,(rowUnary F O T g b k i (w.1 i):R))*(∏j:Cols O.tiles k g,(colUnary F O T g b k j (w.2 j):R)))*
      computed O.tiles s small t z β k g w

theorem correct (φ:TruncatedProbeMenu.Base→+*R) (hl:∀v,Valid b (T.l v)) (hr:∀v,Valid b (T.r v))
    (β:Address s d n) (g:Fin groups) :
    get F O T s small t z β g b=contraction (SelectedRecurrence.childNet s small t z F O β g) := by
  classical
  rw [SelectedRecurrence.child_value,SelectedPacket.value,←(byPacket O.tiles g).symm.sum_comp,
    get,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl;intro w _
  rw [inherited,PersistedPorts.rows F O T φ hl,PersistedPorts.cols F O T φ hr]
  simp only [computed_entry,prod_mul_distrib]
  let A:=∏k,∏i,(rowUnary F O T g b k i ((w k).1 i):R)
  let C:=∏k,∏i:Cols O.tiles k g,(colUnary F O T g b k i ((w k).2 i):R)
  let P:=∏k,entry O.tiles s small t z β k g (w k)
  change (rScale F O T g b*cScale F O T g b)*(A*C*P)=
    (rScale F O T g b*A)*(cScale F O T g b*C)*P
  ring

/-- The primitive interface is definitional for a network supplied as
original creation-time word tables. -/
def rawNetwork {E V W:Type} [Fintype E] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (l:E→V) (r:E→W) (A:Tables l Bool (Word p)) (D:Tables r Bool (Word p)) : Net R :=
  ofTables l r (fun v x=>((A v x).val:R)) (fun v x=>((D v x).val:R))

def rawRecord {E V W:Type} [Fintype E] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (l:E→V) (r:E→W) (A:Tables l Bool (Word p)) (D:Tables r Bool (Word p)) :
    @Record R _ (rawNetwork (R:=R) l r A D) (inferInstanceAs (DecidableEq V)) (inferInstanceAs (DecidableEq W)) p where
  l:=A
  r:=D
  left _ _:=rfl
  right _ _:=rfl

#print axioms correct
#print axioms rawRecord

end Paper7.SelectedChild
