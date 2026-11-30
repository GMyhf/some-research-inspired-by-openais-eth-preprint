import Paper7.OrdinaryMenuFillOrder
import Paper7.FinitePrecisionOrdinaryMenu

/-! Enumerate the real wires and real packet slots in each full ordered
class, then pair their ordinals. The resulting placement uses only old
incidences and the public full component labels. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFilling SourceHost NativePackets NativeNetwork ModeLabels MarkerBatch
open scoped Classical BigOperators
variable {a r b h:ℕ} {U V R:Type} [Fintype U] [Fintype V] [CommRing R]
variable (own:U×Bool→V) (l:V→Word a r) (c:U→Word a r)
def row (H:ℕ):V⊕(Added own l c H×Bool)→Word a r:=
  Sum.elim l (fun v=>newLeft (Order.digits a r) (oldLoad own l c) (evenCol own l c) H v.1 v.2)
def key (v:OrdinaryMenu.E own l c b):Cell a r:=
  (row own l c (height a b) (Sum.map own id v),colWord own l c (height a b) (Sum.map Prod.fst Prod.fst v))
variable (room:∀i j,adjust (oldLoad own l c i j)≤height a b)
include room in
theorem fiber (z:Cell a r):Fintype.card (Fibre (key (b:=b) own l c) z)=height a b:=by
  let L:=oldLoad own l c
  let H:=height a b
  let T:OrdinaryMenu.Tensors own ℤ:=fun _ _=>0
  let N:=combined own l c H T
  let left:=row own l c H;let right:=colWord own l c H
  let e:Fibre (key (b:=b) own l c) z≃{v:N.E//left (N.left v)=z.1 ∧ right (N.right v)=z.2}:=
    Equiv.subtypeEquivRight (fun _=>Prod.ext_iff)
  apply (Fintype.card_congr e).trans
  change load (left∘N.left) (right∘N.right) z.1 z.2=H
  rw [load_sum]
  change (∑e:(U×Bool)⊕(Added own l c H×Bool),if left (N.left e)=z.1 ∧ right (N.right e)=z.2 then 1 else 0)=H
  rw [Fintype.sum_sum_type]
  change (∑e:U×Bool,if l (own e)=z.1 ∧ c e.1=z.2 then 1 else 0)+
    (∑e:Added own l c H×Bool,if newLeft (Order.digits a r) L (evenCol own l c) H e.1 e.2=z.1 ∧
      newCol L H e.1=z.2 then 1 else 0)=H
  have H₀:Even H:=⟨b*2*2^a,by unfold H height;ring⟩
  simpa only [L,oldLoad,load_sum,Function.comp_apply] using
    balanced (Order.digits a r) L (evenCol own l c) H H₀ room z.1 z.2

def cells (a r:ℕ):Order (Cell a r):=(Order.digits a r).prod (Order.digits a r)
def copies (b:ℕ):Order (Copies b):=(Order.fin b).prod (Order.fin 4)
def seats (a r b:ℕ):Order (Seat a r b):=(((cells a r).prod (copies b)).prod (Order.fin (2^a)))
def wires (names:Order U):Order (OrdinaryMenu.E own l c b):=
  let d:FillFiles.Data:=⟨a,r,oldLoad own l c,height a b⟩
  (names.prod Order.bool).sum (d.added.prod Order.bool)
/-- Inside a full oriented class, copies and slots give a direct public
mixed-radix name. The slot determines which two base words were placed. -/
def classSize (j:Cell a r):Order (Fibre (cell (b:=b)) j):=by
  let o:=(copies b).prod (Order.fin (2^a))
  refine ⟨o.n,o.name.trans ?_⟩
  exact {
    toFun:=fun z=>⟨(SourceSeats.chart a r b).symm (j,z),congrArg Prod.fst ((SourceSeats.chart a r b).apply_symm_apply (j,z))⟩
    invFun:=fun z=>((SourceSeats.chart a r b) z.val).2
    left_inv:=fun z=>congrArg Prod.snd ((SourceSeats.chart a r b).apply_symm_apply (j,z))
    right_inv:=by
      intro z;apply Subtype.ext;apply (SourceSeats.chart a r b).injective;rw [Equiv.apply_symm_apply]
      exact Prod.ext z.property.symm rfl}
def base (names:Order U):Seat a r b≃OrdinaryMenu.E own l c b:=
  assemble (key own l c) (fun j=>Order.equal (classSize (b:=b) j)
    ((wires own l c names).restrict (fun z=>key own l c z=j)) ((class_size j).trans (fiber own l c room j).symm))
theorem base_cell (names:Order U) (s:Seat a r b):key own l c (base own l c room names s)=cell s:=assemble_cell _ _ _
def bits (a:ℕ):Order (Vec a):=⟨2^a,(Order.digits a 2).name.trans (Equiv.piCongrRight (fun _=>(ZMod.finEquiv 2).toEquiv))⟩
def batches (a:ℕ):Order (Batch a):=(bits a).prod ((⟨2,(ZMod.finEquiv 2).toEquiv⟩:Order Bit).prod (bits a))
def halves (ha:0<a):Copies (2*OrdinaryMenu.baselineQuarter a h)≃Copies (OrdinaryMenu.baselineQuarter a h)⊕(Fin h×Batch a):=
  Order.equal (copies _) ((copies _).sum ((Order.fin h).prod (batches a))) (by
    rw [Fintype.card_sum,Fintype.card_prod (α:=Fin h),Fintype.card_fin]
    rw [←OrdinaryMenu.marker_balance a h ha]
    simp only [Fintype.card_prod,Fintype.card_fin];ring)
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.fiber
#print axioms Paper7.OrdinaryMenuPublic.base_cell
