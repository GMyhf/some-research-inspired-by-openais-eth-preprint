import Paper7.NativeDfsCreationRoot
import Paper7.NativeDfsLeafPortFile

/-! A single leaf request carries the original creation frame and
identifier, then exactly the incident mask bits in physical edge
order. Both parts are read from the same real frame. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.CreationRequest
open NativeDfsNetwork.Directory.Creation NativeDfsNetwork.PortWords
open NativeMoment NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTrial NativeGraphTable
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionExposedPublicPowers

def env (E V B q RV RE:ℕ):Fin 6→ℕ:=![E,V,B,q,RV,RE]
def originalWidth:Term 6:=(((Term.constant 7).times (.var 4)).plus ((Term.constant 24).times (.var 5))).plus (.constant 1)
def both:Term 6:=(Term.var 1).plus (.var 2)
def rowWidth:Term 6:=(.constant 2:Term 6).times originalWidth
def reserved:Term 6:=((Term.var 0).times (both.plus (.constant 3))).plus (rowWidth.times both)
def radix:Term 6:=((((reserved.plus (.var 0)).plus both).plus rowWidth).plus (.var 3)).plus (.constant 1)
def key (s:Bool):Term 6:=if s then (Term.var 1).plus (.var 3) else .var 3

def inner (side:Bool):Plan 8:=
  let e:Term 8:=(Term.var (k:=6) 0).up.up;let a:=spinsAt e index.up index
  let width:=rowWidth.up.up;let owner:Term 8:=(Term.var (k:=6) 3).up.up
  let i:=(key side).up.up
  .seq (interval ((a.plus e).plus (width.times i)) width)
    (collect side reserved.up.up radix.up.up (.constant 0) a e index.up index owner)
def query (side:Bool):Plan 6:=chooseWidth reserved radix (.var 1)
  (chooseWidth reserved.up radix.up (Term.var (k:=6) 2).up (inner side))

def file (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X σ:Fin E→Bool) (B:ℕ) (p:ℕ→Origin):List Bool:=
  rawEdges x y Y X++(List.ofFn σ++savedFile B (V+H) p)
theorem bounds (E V H q RV RE:ℕ):
    let B:=originWidth RV RE;let v:=env E V H q RV RE
    originalWidth.eval v=B ∧ rowWidth.eval v=2*B ∧
    reserved.eval v=E*(V+H+3)+2*B*(V+H) ∧ radix.eval v=reserved.eval v+E+(V+H)+2*B+q+1:=by
  let v:=env E V H q RV RE;let B:=originWidth RV RE
  have a:originalWidth.eval v=B:=by change ((Term.constant 7).times _).eval v+((Term.constant 24).times _).eval v+1=_;rw [Term.times_value,Term.times_value];rfl
  have b:rowWidth.eval v=2*B:=by rw [rowWidth,Term.times_value,a];rfl
  refine ⟨a,b,?_,?_⟩
  · change ((Term.var 0).times (both.plus (.constant 3))).eval v+(rowWidth.times both).eval v=_
    rw [Term.times_value,Term.times_value,b];rfl
  · change reserved.eval v+E+(V+H)+rowWidth.eval v+q+1=_;rw [b]

theorem output (side:Bool) (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X σ:Fin E→Bool) (q RV RE:ℕ) (p:ℕ→Origin)
    (real:q<(if side then H else V)):
    let B:=originWidth RV RE;let v:=env E V H q RV RE;let data:=file x y Y X σ B p
    let m:=rows 0 (memory data) ((family reserved radix).rows v);let i:=if side then V+q else q
    text_ (radix.eval v) m ((top reserved radix).eval v) (query side) v=
      pair B (p i).1 (p i).2++selected side x y q σ:=by
  let B:=originWidth RV RE;let v:=env E V H q RV RE;let w:=extend (extend v V.size) H.size
  let raw:=rawEdges x y Y X;let src:=file x y Y X σ B p;let m:=rows 0 (memory src) ((family reserved radix).rows v)
  let U:=radix.eval v;let C:=(top reserved radix).eval v;let N:=reserved.eval v
  let i:=if side then V+q else q
  have sz:=bounds E V H q RV RE
  have vb:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
  have hb:H.size≤H:=Nat.size_le.mpr Nat.lt_two_pow_self
  have bits:raw.length=E*(V.size+H.size+2):=raw_size ..
  have old:raw.length+E≤E*(V+H+3):=by rw [bits,←Nat.mul_succ];exact Nat.mul_le_mul_left _ (by omega)
  have size_:src.length≤N:=by
    change (raw++(List.ofFn σ++savedFile B (V+H) p)).length≤N
    rw [List.length_append,List.length_append,List.length_ofFn,saved_length,show N=E*(V+H+3)+2*B*(V+H) from sz.2.2.1];omega
  have bound:U=N+E+(V+H)+2*B+q+1:=sz.2.2.2
  have cap:N≤C:=Nat.le_add_right ..
  obtain ⟨grid,keep⟩:=power_grid reserved radix v (memory src)
  have all_:view m 0 src.length=src:=(below_view (memory src) m N 0 src.length keep (by omega)).trans (memory_view src)
  obtain ⟨ar,tail⟩:=view_split m 0 raw (List.ofFn σ++savedFile B (V+H) p) all_
  rw [Nat.zero_add] at tail
  obtain ⟨sp,pr⟩:=view_split m raw.length (List.ofFn σ) (savedFile B (V+H) p) tail
  rw [List.length_ofFn] at sp pr
  have bits_:∀j:Fin E,m (raw.length+j.val:ℕ)=σ j:=view_field m raw.length E σ sp
  have root:i<V+H:=by cases side <;>simp only [i,if_true,Bool.false_eq_true,if_false] at * <;>omega
  have parent:=blocks_field (2*B) (V+H) (raw.length+E) i (fun j=>pair B (p j).1 (p j).2) (fun _=>pair_length ..) m root pr
  have dims_:(Term.var (k:=6) 0).up.up.eval w=E ∧ index.up.eval w=V.size ∧ index.eval w=H.size:=by
    simp only [w,Term.lifted,index_value,and_true];rfl
  let et:Term 8:=(Term.var (k:=6) 0).up.up;let loc:=spinsAt et index.up index
  have addr:loc.eval w=raw.length:=by
    dsimp only [loc];rw [spinsAt,Term.times_value,show et.eval w=E from dims_.1,bits]
    change E*(index.up.eval w+index.eval w+2)=_;rw [dims_.2.1,dims_.2.2]
  have pwr:Powers m (reserved.up.up.eval w) (radix.up.up.eval w) C:=by simpa only [w,Term.lifted] using grid
  have S:raw.length+E+2*B*(V+H)≤C:=by have nval:N=E*(V+H+3)+2*B*(V+H):=sz.2.2.1;omega
  have idx:((key side).up.up).eval w=i:=by simp only [w,Term.lifted];cases side <;>rfl
  have q_:((Term.var (k:=6) 3).up.up).eval w=q:=by simp only [w,Term.lifted];rfl
  have uw:radix.up.up.eval w=U:=by simp only [w,Term.lifted,U]
  have bw:rowWidth.up.up.eval w=2*B:=by simp only [w,Term.lifted];exact sz.2.1
  have a_:(((loc.plus et).plus (rowWidth.up.up.times (key side).up.up))).eval w=raw.length+E+2*B*i:=by
    change loc.eval w+et.eval w+(rowWidth.up.up.times (key side).up.up).eval w=_
    rw [addr,show et.eval w=E from dims_.1,Term.times_value,bw,idx]
  have upto:2*B*i+2*B≤2*B*(V+H):=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ root
  have origin:=interval_ ((loc.plus et).plus (rowWidth.up.up.times (key side).up.up)) rowWidth.up.up U w m C
    (by rw [bw];omega) (by rw [a_,bw];omega)
  rw [a_,bw,parent] at origin
  have scans:=collected side reserved.up.up radix.up.up (.constant 0) loc et index.up index (Term.var (k:=6) 3).up.up w m C x y Y X σ
    pwr dims_.2 (q_ ▸ real) dims_.1 (by rw [uw];exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
    (by rw [uw];omega) (by change 0+raw.length≤C;omega) ar (by rw [addr];omega) (addr ▸ bits_)
  rw [q_] at scans
  have left_:=choose_width reserved radix (.var 1) (chooseWidth reserved.up radix.up (Term.var (k:=6) 2).up (inner side)) v m C grid (show V<U by omega)
  have right_:=choose_width reserved.up radix.up (Term.var (k:=6) 2).up (inner side) (extend v V.size) m C
    (by simpa only [Term.lifted] using grid) (by rw [Term.lifted,Term.lifted];change H<U;omega)
  dsimp only;apply left_.trans;apply right_.trans;exact congrArg₂ List.append origin scans

end Paper7.NativeDfsLeaf.CreationRequest
#print axioms Paper7.NativeDfsLeaf.CreationRequest.output
