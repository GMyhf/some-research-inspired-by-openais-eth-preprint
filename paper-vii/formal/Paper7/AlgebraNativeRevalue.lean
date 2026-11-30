import Paper7.AlgebraNativeFiniteOrder

/-! Re-evaluating a fixed native graph changes only its table entries.
The public packing, modes, probes, creation widths and address types
are retained literally. -/

namespace Paper7.NativeNetwork

variable {A B : Type}

def revalue (f : A→B) (N : Net A) : Net B where
  E:=N.E
  V:=N.V
  W:=N.W
  eFinite:=N.eFinite
  vFinite:=N.vFinite
  wFinite:=N.wFinite
  left:=N.left
  right:=N.right
  lval v x:=f (N.lval v x)
  rval v x:=f (N.rval v x)
  llocal v x y h:=congrArg f (N.llocal v x y h)
  rlocal v x y h:=congrArg f (N.rlocal v x y h)

theorem revalue_contraction [CommRing A] [CommRing B] (f : A→+*B) (N : Net A) :
    contraction (revalue f N)=f (contraction N) := by
  simp only [contraction,revalue,map_sum,map_mul,map_prod]

namespace Packing

def revalue (f : A→B) {N : Net A} {a k : ℕ} (F : Packing N a k) : Packing (NativeNetwork.revalue f N) a k where
  P:=F.P
  M:=F.M
  rowWire:=F.rowWire
  colWire:=F.colWire
  aligns:=F.aligns

end Packing

namespace Ownership

def revalue (f : A→B) {N : Net A} {a k d r : ℕ} {F : Packing N a k}
    (O : Ownership F d r) : Ownership (F.revalue f) d r where
  tiles:=O.tiles
  rg:=O.rg
  cg:=O.cg
  row_in:=O.row_in
  col_in:=O.col_in

end Ownership

namespace Padding

def revalue (f : A→B) {N : Net A} {a k d : ℕ} {F : Packing N a k} {O : Ownership F d 64}
    (P : Padding F O) : Padding (F.revalue f) (O.revalue f) where
  capacity:=P.capacity
  row:=P.row
  col:=P.col
  padded:=P.padded

end Padding

end Paper7.NativeNetwork

namespace Paper7.NativeShadow

open NativeNetwork
attribute [local instance] Classical.propDecidable

variable {S A B R K : Type} [CommRing S] [CommRing A] [CommRing B]
  [CommRing R] [CommRing K] [Algebra ℚ R] [Algebra ℚ K]

namespace Frozen

variable {N : Net A} (G : Frozen S N)

def revalue (f : A→B) : Frozen S (NativeNetwork.revalue f N) where
  a:=G.a
  B:=G.B
  u:=G.u
  ha:=G.ha
  hu:=G.hu
  hu_le:=G.hu_le
  F:=G.F.revalue f
  positive:=G.positive
  u_wires:=G.u_wires
  views t:=(G.views t).revalue f
  symbols:=G.symbols
  printed:=G.printed
  padding t:=(G.padding t).revalue f
  probes:=G.probes
  separated:=G.separated

end Frozen

structure Compatible (D : Order S A R) (D' : Order S B K) (f : A→+*B) : Prop where
  base : D'.base=D.base
  chosen : D'.chosen=D.chosen
  coefficients : D'.coeff=f.comp D.coeff

namespace Frozen

variable {N : Net A} (D : Order S A R) (D' : Order S B K) (f : A→+*B)
  (compatible : Compatible D D' f) (G : Frozen S N)

include compatible in
theorem posted_revalue (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64)
    (k : Fin G.B) (x : NativeTiles.Bits (G.views t).tiles g) :
    (G.revalue f).posted D' p t j β g k x=f (G.posted D p t j β g k x) := by
  simp only [posted,revalue,compatible.chosen,compatible.coefficients,RingHom.comp_apply]
  rfl

include compatible in
theorem child_revalue (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    (G.revalue f).child D' p t j β g=NativeNetwork.revalue f (G.child D p t j β g) := by
  unfold child attach NativeNetwork.revalue
  congr 1
  · funext v x
    cases v <;> rfl
  · funext k x
    exact G.posted_revalue D D' f compatible p t j β g k (bitView G.F (G.views t) g x)

end Frozen

#print axioms Frozen.child_revalue

end Paper7.NativeShadow
