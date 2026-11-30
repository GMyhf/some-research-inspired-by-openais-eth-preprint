import Paper7.OrdinaryMenuArtificialFamilies
import Paper7.OrdinaryMenuCertifiedGroupMask

/-! Replace only the literal coefficients on a general-tensor core.
The two endpoints of each appended physical marker use its same fixed
Boolean value after reduction to a native word. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Artificial
open NativeNetwork NativePackets NativeTiles NativePacketSum NativeMesh NativeShadow SelectedPacket ModeLabels
open scoped Classical
variable {A C S:Type} [CommRing A] [CommRing C] [CommRing S] {N:Net A} {n a B d r:ℕ} {bits:Fin n→Bool}
structure Tables (N:Net A) (C:Type) where
  row:N.V→(N.E→Bool)→C
  col:N.W→(N.E→Bool)→C
  left : ∀ (v : N.V) (x y : N.E → Bool), (∀ e, N.left e = v → x e = y e) → row v x = row v y
  right : ∀ (v : N.W) (x y : N.E → Bool), (∀ e, N.right e = v → x e = y e) → col v x = col v y
namespace Tables
variable (T:Tables N C)
def net:Net C:=⟨N.E,N.V,N.W,N.eFinite,N.vFinite,N.wFinite,N.left,N.right,T.row,T.col,T.left,T.right⟩
def localRows (left:(v:N.V)→({e:N.E//N.left e=v}→Bool)→C)
    (right:(v:N.W)→({e:N.E//N.right e=v}→Bool)→C):Tables N C where
  row v x:=left v (fun i=>x i.val)
  col v x:=right v (fun i=>x i.val)
  left v _ _ h:=congrArg (left v) (funext (fun i=>h i.val i.property))
  right v _ _ h:=congrArg (right v) (funext (fun i=>h i.val i.property))
def reduced (φ:A→+*C):Tables N C where
  row v x:=φ (N.lval v x)
  col v x:=φ (N.rval v x)
  left v x y h:=congrArg φ (N.llocal v x y h)
  right v x y h:=congrArg φ (N.rlocal v x y h)
variable (bs:Fin n→Bool)
def pack (F:Packing (host N bits) a B):Packing (host T.net bs) a B:=
  ⟨F.P,F.M,F.rowWire,F.colWire,F.aligns⟩
def owners (F:Packing (host N bits) a B) (O:Ownership F d r):Ownership (T.pack bs F) d r:=
  ⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
def root (G:Frozen S (host N bits)):Frozen S (host T.net bs) where
  a:=G.a
  B:=G.B
  u:=G.u
  ha:=G.ha
  hu:=G.hu
  hu_le:=G.hu_le
  F:=T.pack bs G.F
  positive:=G.positive
  u_wires:=G.u_wires
  views t:=T.owners bs G.F (G.views t)
  symbols:=G.symbols
  printed:=G.printed
  padding t:=⟨(G.padding t).capacity,(G.padding t).row,(G.padding t).col,(G.padding t).padded⟩
  probes:=G.probes
  separated:=G.separated
end Tables

variable (φ:A→+*C)
private theorem map_row (v:(host N bits).V) (x:(host N bits).E→Bool):
    (host (Tables.reduced (N:=N) φ).net bits).lval v x=φ ((host N bits).lval v x):=by
  cases v with
  | inl _=>rfl
  | inr i=>
    change (if x (.inr i)=bits i then (1:C) else 0)=φ (if x (.inr i)=bits i then 1 else 0)
    rw [apply_ite φ,map_one,map_zero]
private theorem map_col (v:(host N bits).W) (x:(host N bits).E→Bool):
    (host (Tables.reduced (N:=N) φ).net bits).rval v x=φ ((host N bits).rval v x):=by
  cases v with
  | inl _=>rfl
  | inr i=>
    change (if x (.inr i)=bits i then (1:C) else 0)=φ (if x (.inr i)=bits i then 1 else 0)
    rw [apply_ite φ,map_one,map_zero]
private theorem old_row (F:Packing (host N bits) a B) (O:Ownership F d r) (g:Fin r) (x:RowBits O.tiles g):
    φ (retainedRow F O g x)=retainedRow ((Tables.reduced φ).pack bits F) ((Tables.reduced φ).owners bits F O) g x:=by
  simp only [retainedRow,map_prod]
  exact Finset.prod_congr rfl (fun v _=>(map_row (N:=N) (bits:=bits) φ v.val _).symm)
private theorem old_col (F:Packing (host N bits) a B) (O:Ownership F d r) (g:Fin r) (x:ColBits O.tiles g):
    φ (retainedCol F O g x)=retainedCol ((Tables.reduced φ).pack bits F) ((Tables.reduced φ).owners bits F O) g x:=by
  simp only [retainedCol,map_prod]
  exact Finset.prod_congr rfl (fun v _=>(map_col (N:=N) (bits:=bits) φ v.val _).symm)

variable {L:Type} [CommRing L] [Algebra ℚ L] [Algebra TruncatedProbeMenu.Base A] {I:Type} [Fintype I]
  (D:NativeShadow.Order S A L) (basis:Module.Basis I TruncatedProbeMenu.Base A) (G:Frozen S (host N bits))
theorem actual_word (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64):
    let ρ:=NativeWords.reduce A (G.index p t+1)
    let F:=(Tables.reduced (N:=N) ρ).root bits G
    ρ (NativePublicTerminal.lift D G basis p t j β g)=contraction (SelectedRecurrence.childNet
      (G.symbols t) (G.depth_lt t) t.val (ρ (D.coeff (G.probes t j))) F.F (F.views t) (fromPick (G.symbols t) β.val) g):=by
  dsimp only
  apply (NativePublicTerminal.lift_word D G basis p t j β g).trans
  apply (G.child_reduce D p t j β g).trans
  rw [SelectedRecurrence.child_value]
  unfold SelectedPacket.value
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg₂ (·*·) _ rfl
  unfold inherited
  exact congrArg₂ (·*·) (old_row (NativeWords.reduce A _) G.F (G.views t) g _) (old_col (NativeWords.reduce A _) G.F (G.views t) g _)
end Paper7.OrdinaryMenuMarkers.Artificial
#print axioms Paper7.OrdinaryMenuMarkers.Artificial.Tables.root
#print axioms Paper7.OrdinaryMenuMarkers.Artificial.actual_word
