import Paper7.NativeGraphPrintedEdges
import Paper7.NativeGraphPacketSymbols

/-! Write the two actual packet symbols at every original coordinate,
in file order, including all padding packets and all zero bits. -/
namespace Paper7.NativeGraphWriter
open NativeGraphTable NativeGraphLabels NativeGraphProgram NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeMoment NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation

theorem product_blocks (n K:ℕ) (f:ℕ→List Bool):
    blocks (n*K) f=(List.range n).flatMap (fun i=>(List.range K).flatMap (fun j=>f (i*K+j))):=by
  induction n with
  | zero=>simp [blocks]
  | succ n ih=>
    simp only [blocks,Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,List.range_succ,List.flatMap_singleton] at ih ⊢
    exact congrArg₂ List.append ih rfl

def symbolsRow (P:Ports k) (b u p d:Term k):Plan k:=
  .seq (fieldCode b u (.constant 6) (digitField false P b u p d))
       (fieldCode b u (.constant 6) (digitField true P b u p d))
def symbolsFile (P:Ports k) (b u n axis:Term k):Plan k:=
  times n (times axis.up (symbolsRow P.up.up b.up.up u.up.up index.up index))

theorem symbol_pair (P:Ports k) (b u p d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C) (lim:u.eval v=U) (room:64≤U) (wc:W a≤U)
    (j:Fin (packets (graphTag x y a))) (ax:Fin a) (pj:p.eval v=j.val) (di:d.eval v=ax.val):
    let sy:=labels (graphTag x y a)
    text_ U m C (symbolsRow P b u p d) v=CircuitEncoding.Code.field 6 (sy j false ax).val++CircuitEncoding.Code.field 6 (sy j true ax).val:=by
  let sy:=labels (graphTag x y a)
  have one (r:Bool):
      text_ U m C (fieldCode b u (.constant 6) (digitField r P b u p d)) v=CircuitEncoding.Code.field 6 (sy j r ax).val:=by
    have val_:=symbol_read r P b u p d v m C x y ready grid (lim ▸ wc) j ax pj di
    have fit: (sy j r ax).val<64:=(sy j r ax).isLt
    exact field_code b u (.constant 6) (digitField r P b u p d) v m C U _ val_ grid (fit.trans_le room) (by change 6≤U;omega)
      (by change 6≤u.eval v;omega) (lim ▸ fit.le.trans room) fit
  exact congrArg₂ List.append (one false) (one true)

theorem all_symbols (P:Ports k) (b u n axis:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C) (lim:u.eval v=U) (room:64≤U) (wc:W a≤U)
    (pack:n.eval v=packets (graphTag x y a)) (al:axis.eval v=a) (np:n.eval v≤U) (aa:a≤U):
    text_ U m C (symbolsFile P b u n axis) v=NativePhysicalSlots.File.words (labels (graphTag x y a)):=by
  let tag:=graphTag x y a;let sy:=labels tag
  rw [symbolsFile,repeat_ _ _ _ _ _ _ np,pack,NativePhysicalSlots.File.words,product_blocks]
  apply List.flatMap_congr;intro p hp;let j:Fin (packets tag):=⟨p,List.mem_range.mp hp⟩
  let h:=extend v p
  have av:axis.up.eval h=a:=(Term.lifted ..).trans al
  rw [repeat_ _ _ _ _ _ _ (av ▸ aa),av]
  have byCoord:(List.range (2*a)).flatMap (fun r=>CircuitEncoding.Code.field 6 (wordAt sy (p*(2*a)+r)))=
      (List.range a).flatMap (fun d=>(List.range 2).flatMap (fun t=>CircuitEncoding.Code.field 6 (wordAt sy (p*(2*a)+(d*2+t))))):=by
    have eq:=product_blocks a 2 (fun r=>CircuitEncoding.Code.field 6 (wordAt sy (p*(2*a)+r)))
    change (List.range (2*a)).flatMap _=_;rw [Nat.mul_comm 2 a];exact by simpa only [blocks,Nat.mul_comm 2 a] using eq
  rw [byCoord];apply List.flatMap_congr;intro d hd;let ax:Fin a:=⟨d,List.mem_range.mp hd⟩
  let z:=extend h d
  have eq:=symbol_pair P.up.up b.up.up u.up.up index.up index z m C U x y ((ready.lifted p).lifted d)
  simp only [z,h,Term.lifted,index_value] at eq
  have emitted:=eq grid lim room wc j ax rfl rfl
  have val_ (t:Bool):wordAt sy (p*(2*a)+(d*2+t.toNat))=(sy j t ax).val:=by
    have cert:=word_position sy j ax t
    change wordAt sy (p*(2*a)+2*d+t.toNat)=_ at cert
    rw [Nat.mul_comm d 2,←Nat.add_assoc];exact cert
  change _=CircuitEncoding.Code.field 6 (wordAt sy (p*(2*a)+(d*2+0)))++(CircuitEncoding.Code.field 6 (wordAt sy (p*(2*a)+(d*2+1)))++[])
  rw [List.append_nil,show wordAt sy (p*(2*a)+(d*2+0))=_ from val_ false,show wordAt sy (p*(2*a)+(d*2+1))=_ from val_ true]
  exact emitted

end Paper7.NativeGraphWriter
#print axioms Paper7.NativeGraphWriter.all_symbols
