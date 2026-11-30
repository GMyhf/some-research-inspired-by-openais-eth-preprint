import Paper7.RegionDeploymentRow
/-! After a real regional D2 reply, store its complete signed result.
Overflow of the actual interface counter moves to the next explicit
record, whose width is read from its own header. The empty tail halts. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def fallback:Region:=⟨0,0,0,⟨0,0,0,0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩,[],[]⟩
def head_ (rs:List Region):Region:=rs.head?.getD fallback
def rest_ (rs:List Region):List Region:=rs.tail

theorem empty_iff (s:List Region):(tailFile s).length=0↔s=[]:=by
  cases s with
  | nil=>simp [tailFile,records]
  | cons a xs=>rw [tail_cons,Product.pair_size];simp

structure Cursor where
  row:Row
  ordinal:ℕ
  valid:ordinal<2^row.region.ports
  bits:row.address=MaskFile.mask row.region.ports ordinal
  vertex:row.name<2^row.U
  sized:row.region.ports≤row.U
  reply:Word

namespace Cursor
def key (c:Cursor):Key c.row.U:=⟨c.row.name,c.row.address,c.vertex,by rw [c.bits,MaskFile.size];exact c.sized⟩
def written (c:Cursor):Sheet c.row.U:=c.row.table_++[(c.key,c.reply)]
def more (c:Cursor):Row:={c.row with table_:=c.written,address:=MaskFile.mask c.row.region.ports (c.ordinal+1)}
def other (c:Cursor):Row:=
  ⟨c.row.U,c.row.origin,c.row.name+1,head_ c.row.later,rest_ c.row.later,MaskFile.mask (head_ c.row.later).ports 0,c.written⟩
def carry (c:Cursor):Bool:=decide (c.ordinal+1=2^c.row.region.ports)
def input (c:Cursor):Word:=false::c.row.state
def saved (c:Cursor):Word:=pair c.reply c.input
def after (c:Cursor):Word:=if (tailFile c.row.later).length=0 then true::bank c.written else false::c.other.state
def result (c:Cursor):Word:=if c.carry then c.after else false::c.more.state
def output (c:Cursor):Word:=c.reply

theorem original:Prints input (Row.state∘row):=dropOne (fun _:Cursor=>false) (Row.state∘row)
theorem loaded:Prints saved (Row.state∘row):=(copy saved).second.then_ original
theorem appended:Prints saved (fun c=>bank c.written):=by
  let rd:=loaded
  have W:=rd.then_ (Row.limit.reindex row);have vid:=rd.then_ (Row.index_.reindex row)
  have pins:=rd.then_ (Row.addr.reindex row);have book_:=rd.then_ (Row.prior.reindex row)
  have pick:=key_file (fun c:Cursor=>c.row.U) key W vid pins
  exact store_file (fun c:Cursor=>c.row.U) key (fun c=>c.row.table_) reply pick book_ (copy saved).first

theorem advance:Prints saved (fun c=>c.carry::c.more.address):=by
  have old:=loaded.then_ (Row.addr.reindex row)
  exact (old.congr bits).then_ (MaskFile.advanced.reindex (fun c:Cursor=>⟨c.row.region.ports,c.ordinal,c.valid⟩))

theorem next_same:Prints saved (fun c=>false::c.more.state):=by
  let rd:=loaded
  have inc:=advance.then_ (dropOne carry (fun c:Cursor=>c.more.address))
  exact (rd.first.both (rd.second.first.both (rd.second.second.first.both (inc.both appended)))).tag false

theorem tail_:Prints saved (fun c=>tailFile c.row.later):=loaded.second.second.first.second
theorem normalized:Prints saved (fun c=>tailFile (head_ c.row.later::rest_ c.row.later)):=by
  apply (tail_.ifEmpty (constant saved (tailFile [fallback])) tail_).congr;intro c
  cases e:c.row.later with
  | nil=>rfl
  | cons a xs=>rw [if_neg (fun h=>List.cons_ne_nil _ _ ((empty_iff _).mp h))];rfl

theorem next_region:Prints saved (fun c=>false::c.other.state):=by
  have width_:Prints saved (fun c=>tally ((head_ c.row.later).ports)):=
    normalized.first.first.then_ (tuple_field (fun c:Cursor=>(head_ c.row.later).params) (0:Fin 6))
  have mask_:Prints saved (fun c=>MaskFile.mask (head_ c.row.later).ports 0):=
    (zero_word width_).congr (fun _=>(NativeBinary.low_zero _).symm)
  exact (loaded.first.both ((loaded.second.first.successor).both (normalized.both (mask_.both appended)))).tag false

theorem post:Prints saved result:=by
  have branch:Prints saved after:=by
    apply (tail_.ifEmpty (appended.tag true) next_region).congr
    intro c;rfl
  have flag:=advance.then_ (MaskFile.takeBit carry (fun c:Cursor=>c.more.address))
  exact MaskFile.choose flag branch next_same

theorem step (D:Decider) (d:Fin D.k):∃M:Decider,∃m:Fin M.k,∃A e:ℕ,∀(c:Cursor) (t W:ℕ),
    FileCall.Returns D d (Fields.word c.row.state) (Fields.word c.reply) t W→
    let P:=A*(c.input.length+c.reply.length+1)^e
    ∃u≤P+t,FileCall.Returns M m (Fields.word c.input) (Fields.word c.result) u (P+W):=
  callback original post D d

end Cursor
end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.Cursor.step
