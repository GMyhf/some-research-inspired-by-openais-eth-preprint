import Paper7.RegionRamWire
import Paper7.RegionDeploymentBoot
/-! The outer counter carries the original descriptors and current port
bits on tapes. Its bank is separate bit RAM, so advancing the counter
never copies the table accumulated in previous regions. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf

def clear (r:Row):Row:={r with table_:=[]}
def clean (c:Cursor):Cursor:={c with row:=clear c.row,reply:=[]}
def eraseRow (w:Word):Word:=
  let a:=split 0 w;let b:=split 0 a.2;let c:=split 0 b.2;let d:=split 0 c.2
  pair a.1 (pair b.1 (pair c.1 (pair d.1 [])))
def reset:Word→Word
  | false::w=>false::eraseRow w
  | _=>[true]

theorem erase_state (r:Row):eraseRow r.state=(clear r).state:=by
  simp only [eraseRow,Row.state,split_pair,clear,bank,frames_,List.map_nil,Archive.book,List.flatMap_nil]

theorem clean_written (c:Cursor):bank (clean c).written=[]:=by
  rfl

theorem equivalent (c:Cursor):reset c.result=(clean c).result:=by
  unfold Cursor.result
  have carry:(clean c).carry=c.carry:=rfl
  have tail_:(clean c).row.later=c.row.later:=rfl
  rw [carry]
  by_cases flag:c.carry=true
  · rw [if_pos flag,if_pos flag,Cursor.after,Cursor.after,tail_]
    split
    · rw [clean_written];rfl
    · rw [reset,erase_state];rfl
  · rw [if_neg flag,if_neg flag,reset,erase_state];rfl

def item (x:Source) (t:ℕ):Row:=
  let v:=x.vertex t;let r:=x.region v
  ⟨x.limit,x.original,v,r,x.rows.drop (v+1),MaskFile.mask r.ports (x.cursor t),[]⟩
def state (x:Source) (t:ℕ):Word:=if t<x.total then (item x t).state else []
def tagged (x:Source) (t:ℕ):Word:=decide (x.total≤t)::state x t
def original (x:Source):Word:=if x.rows.length=0 then [true] else false::x.boot.state

theorem begun:Prints Source.original original:=by
  have tail_:Prints Source.original (fun x=>tailFile x.rows):=(copy Source.original).second
  apply (tail_.ifEmpty (constant Source.original [true]) (Source.begun.tag false)).congr
  intro x;unfold original
  have same:(tailFile x.rows).length=0↔x.rows.length=0:=(empty_iff x.rows).trans List.length_eq_zero_iff.symm
  by_cases h:x.rows.length=0
  · rw [if_pos h,if_pos (same.mpr h)]
  · rw [if_neg h,if_neg (fun k=>h (same.mp k))]

theorem boot_eq (x:Source) (f:x.Values):original x=tagged x 0:=by
  by_cases empty:x.rows.length=0
  · have z:=x.total_zero.mpr empty;simp only [original,empty,if_true,tagged,z,le_refl,decide_true,state,lt_self_iff_false,if_false]
  · have live:0<x.total:=Nat.pos_of_ne_zero (fun z=>empty (x.total_zero.mp z))
    have boot:=x.boot_eq f live;rw [Source.state,if_pos live] at boot
    have erase:=congrArg eraseRow boot;rw [erase_state,erase_state] at erase
    rw [original,if_neg empty,tagged,decide_eq_false (by omega),state,if_pos live];exact congrArg (false::·) erase.symm

theorem following (x:Source) (f:x.Values) (t:ℕ) (go:t<x.total):
    (clean (x.visit f t go)).result=tagged x (t+1):=by
  rw [←equivalent,x.carried f go,tagged]
  by_cases last_:t+1=x.total
  · rw [decide_eq_true last_,decide_eq_true (by omega),state,if_neg (by omega)];rfl
  · have more:t+1<x.total:=by omega
    rw [decide_eq_false last_,decide_eq_false (by omega),Source.state,if_pos more,reset,erase_state,state,if_pos more];rfl

def query (x:Source) (t:ℕ) (live:t<x.total):Demand.Query:=
  ⟨⟨x,x.vertex t,x.current_live live⟩,MaskFile.mask (x.region (x.vertex t)).ports (x.cursor t),MaskFile.size ..⟩

theorem index (x:Source) (t:ℕ) (live:t<x.total):Source.number (query x t live).pins=x.cursor t:=by
  change NativeJetBinaryPower.exponent ((BitStream.low _ (x.cursor t) []).reverse)=_
  rw [NativeJetBinaryPower.padded_value];exact Nat.mod_eq_of_lt (x.position t).2

theorem input_query:Prints (fun r:Row=>false::r.state) (fun r=>pair r.origin (pair (tally r.name) r.address)):=by
  have raw:=dropOne (fun _:Row=>false) Row.state
  exact raw.first.second.both ((raw.then_ Row.index_).both (raw.then_ Row.addr))

theorem next_file:Prints (fun c:Cursor=>(clean c).input) (fun c=>(clean c).result):=by
  let src:=fun c:Cursor=>(clean c).input
  have saved:Prints src (fun c=>(clean c).saved):=(constant src []).both (copy src)
  exact saved.then_ (Cursor.post.reindex clean)

theorem length_state (x:Source) (t:ℕ): (tagged x t).length≤22*(x.limit+1):=by
  unfold tagged state;split
  · rename_i h
    let v:=x.vertex t;have live:v<x.rows.length:=x.current_live h
    have nr:v≤x.limit:=live.le.trans x.all_count
    have pin:=(x.port_limit v)
    have tail_:(tailFile (x.region v::x.rows.drop (v+1))).length≤x.limit:=by
      rw [←x.region_at live];apply (Source.tail_length x.rows v).trans
      unfold Source.limit Source.original tailFile;rw [Product.pair_size];omega
    have src:x.original.length≤x.limit:=by unfold Source.limit;omega
    change (pair (pair (tally x.limit) x.original) (pair (tally v) (pair (tailFile (x.region v::x.rows.drop (v+1)))
      (pair (MaskFile.mask (x.region v).ports (x.cursor t)) [])))).length+1≤_
    simp only [Product.pair_size,tally,List.length_replicate,MaskFile.size,List.length_nil];omega
  · change 1≤_;omega

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.following
#print axioms Paper7.RegionHierarchy.Deployment.Ram.next_file
