import Paper7.NativeDfsPacketLocatedSpins
import Paper7.NativeDfsChildGraph
/-! The regenerated physical row and column banks of a created packet
are exactly the child edge assignment read through the two incidence
bijections of the original tensor network. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Packing NativeGraphLabels Scan PortWords
open NativeTiles NativeNetwork ModeLabels SelectedRows

abbrev Request.tag (r:Request):=graphTag r.x r.y r.a
abbrev Request.loc (r:Request):=placement r.tag
abbrev Request.sheet (r:Request):=fromEdges r.loc
abbrev Request.symbols (r:Request):=NativePhysicalSlots.symbols (labels r.tag) r.d
abbrev Request.tile (r:Request):=r.sheet.tile r.symbols r.d.val
abbrev Request.actual (r:Request):=inputBits r.loc (labels r.tag) r.p r.d r.g r.Y r.X
abbrev Request.rows_ (r:Request):=rowGroup r.x r.y r.d
abbrev Request.cols_ (r:Request):=colGroup r.x r.y r.d

def Request.rowEdge (r:Request) (i:Fin (r.tile.rows r.p r.g)):Fin r.E:=
  (seats r.loc (unique r.tag)).symm ⟨r.p,r.tile.rowAt r.p ⟨r.g,i⟩⟩
def Request.colEdge (r:Request) (v:ModeLabels.Tile r.d.val) (i:Fin (r.tile.cols r.p r.g v)):Fin r.E:=
  (seats r.loc (unique r.tag)).symm ⟨r.p,r.tile.colAt r.p ⟨r.g,v,i⟩⟩

theorem row_member (r:Request) (i:Fin (r.tile.rows r.p r.g)):r.rows_ (r.x (r.rowEdge i))=r.g:=
  row_group r.x r.loc (unique r.tag) r.symbols r.rows_ (fun e=>(port_labels r.tag e r.d).1) r.p r.g i

theorem col_member (r:Request) (v:ModeLabels.Tile r.d.val) (i:Fin (r.tile.cols r.p r.g v)):r.cols_ (r.y (r.colEdge v i))=r.g:=
  col_group r.y r.loc (unique r.tag) r.symbols r.cols_ (fun e=>(port_labels r.tag e r.d).2) r.p r.g v i

theorem row_bit (r:Request) (i:Fin (r.tile.rows r.p r.g)):
    r.actual.1 i=r.σ (halfNumber r.x r.y r.rows_ r.cols_ r.g (.inl ⟨r.rowEdge i,row_member r i⟩)):=by
  let j:=r.rowEdge i
  have seat:r.loc j=(r.p,physical (rowMask r.sheet r.symbols r.d.val r.p r.g) i):=
    (lookup r.loc (unique r.tag) r.p (r.tile.rowAt r.p ⟨r.g,i⟩)).trans
      (congrArg (fun z=>(r.p,z)) (row_slot r.sheet r.symbols r.d.val r.p r.g i))
  have same:=flag_at r.loc (unique r.tag) r.Y j
  rw [seat] at same
  exact same.trans (row_selected r j (congrArg Prod.fst seat) (row_member r i))

theorem col_bit (r:Request) (v:ModeLabels.Tile r.d.val) (i:Fin (r.tile.cols r.p r.g v)):
    r.actual.2 ⟨v,i⟩=r.σ (halfNumber r.x r.y r.rows_ r.cols_ r.g (.inr ⟨r.colEdge v i,col_member r v i⟩)):=by
  let j:=r.colEdge v i;let ord:=r.sheet.order r.symbols r.d.val r.p r.g;let t:=ord.symm ⟨v,i⟩
  have at_:ord t=⟨v,i⟩:=ord.apply_symm_apply _
  have phys:=col_slot r.sheet r.symbols r.d.val r.p r.g t
  change r.sheet.layout.rowSlot r.p (r.tile.colAt r.p ⟨r.g,(ord t).1,(ord t).2⟩)=_ at phys
  rw [at_] at phys
  have seat:r.loc j=(r.p,physical (colMask r.sheet r.symbols r.d.val r.p r.g) t):=
    (lookup r.loc (unique r.tag) r.p (r.tile.colAt r.p ⟨r.g,v,i⟩)).trans (congrArg (fun z=>(r.p,z)) phys)
  have same:=flag_at r.loc (unique r.tag) r.X j
  rw [seat] at same
  have initial:=selected_bit r.sheet r.symbols r.d.val r.p r.g (flags r.loc r.p r.Y) (flags r.loc r.p r.X) t
  change r.actual.2 (ord t)=_ at initial
  rw [at_] at initial
  exact initial.trans (same.trans (col_selected r j (congrArg Prod.fst seat) (col_member r v i)))

end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.row_bit
#print axioms Paper7.NativeDfsNetwork.PacketPorts.col_bit
