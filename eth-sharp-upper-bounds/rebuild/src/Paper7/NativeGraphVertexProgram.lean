import Paper7.NativeGraphVertices
import Paper7.NativeGraphMeasuredFields

/-! On the measured source, the same program constructs its entire
dyadic comparison table, reads every original incidence, and runs
all original graph label trials. -/
namespace Paper7.NativeGraphProgram
open NativeGraphLabels NativePhysicalSlots.Packing NativeGraphTrial NativeGraphCounter NativeGraphMeasure
open NativeBinary NativePhysicalSlots.File WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedPublicPowers
def u:Term 7:=budget (fun i=>.var (Fin.castLE (by decide) i))
def edgeBase:Term 7:=top u u
def root:Term 7:=edgeBase.plus (((Term.var 1).plus (.var 2)).times (.var 0))
def dims:Dims 7:=![.var 0,.var 1,.var 2,.var 6,edgeBase,root]
def final_:Term 7:=beginT dims ((Term.var 1).plus (.var 2))
def parser:Family 7:=scan u u (.constant 0) (.var 4) (.var 5) (.var 1) (.var 2) (.var 0) edgeBase
def program:Family 7:=.seq (PermissionExposedPublicPowers.family u u) (.seq parser (NativeGraphTrial.run dims))

def State (m:ℤ→Bool) (v:Fin 7→ℕ) (a:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):Prop:=
  let U:=u.eval v;let last:=final_.eval v;let pt:=edgeBase.eval v;let nodes:=root.eval v;let N:=tests E a;let K:=W a
  Powers m U U last ∧ agree U m (memory (rawEdges x y Y X)) ∧
  pins m last pt V B E (ids x) (ids y) ∧ Past m last nodes (str N K) (off N K) K (V+B) (history x y a)

theorem complete (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):
    let v:=widths E V B a;let m:=memory (rawEdges x y Y X)
    State (rows 0 m (program.rows v)) v a x y Y X:=by
  let v:=widths E V B a;let xs:=rawEdges x y Y X;let m:=memory xs;let U:=sum_ E V B a
  let power:=PermissionExposedPublicPowers.family u u
  let p:=rows 0 m (power.rows v);let q:=rows 0 p (parser.rows v)
  let H:=root.eval v;let A:=edgeBase.eval v;let C:=final_.eval v;let N:=tests E a;let K:=W a
  have uv:u.eval v=U:=budget_ ..
  have av:A=U+(U+1)*(U+1):=by change (top u u).eval v=_;simp only [top,inc,Term.plus,Term.times_value,Term.eval,Bin.eval,uv]
  have rootv:H=A+(V+B)*E:=by change root.eval v=_;rw [root];simp only [Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
  have dims_: (dims 0).eval v=E ∧ (dims 1).eval v=V ∧ (dims 2).eval v=B ∧ (dims 3).eval v=K:=⟨rfl,rfl,rfl,rfl⟩
  have finalv:C=begin_ H N K (V+B):=by rw [show C=(beginT dims ((Term.var 1).plus (.var 2))).eval v from rfl,at_begin];rfl
  have hA:A≤H:=rootv ▸ Nat.le_add_right ..
  have hH:H≤C:=finalv ▸ Nat.le_add_right ..
  have uA:U≤A:=av ▸ Nat.le_add_right ..
  obtain ⟨gr,kept⟩:=power_grid u u v m
  change Powers p (u.eval v) (u.eval v) A at gr
  have vlim:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
  have blim:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
  have sizes:V.size+B.size+2≤V+B+2:=by omega
  have bound:xs.length≤U:=by dsimp only [xs];rw [raw_size];exact (Nat.mul_le_mul_left E sizes).trans (Nat.le_add_left ..)
  have ptr:max (max V B) (max V.size B.size)≤u.eval v:=by rw [uv];unfold U sum_;omega
  have actual:view p 0 xs.length=xs:=(view_congr p m 0 xs.length (fun i hi=>kept _ (uv ▸ by omega))).trans (memory_view xs)
  obtain ⟨saved,pins_⟩:=scanned u u (.constant 0) (.var 4) (.var 5) (.var 1) (.var 2) (.var 0) edgeBase v p x y Y X
    gr ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ptr (by change 0+xs.length≤A;omega) actual
  change pins q (A+(V+B)*E) A V B E (ids x) (ids y) at pins_;rw [←rootv] at pins_
  obtain ⟨original,last⟩:=vertices dims v q x y dims_ pins_
  let out:=rows 0 q ((NativeGraphTrial.run dims).rows v)
  change agree H out q at original
  change Past out (begin_ H N K (V+B)) H (str N K) (off N K) K (V+B) (history x y a) at last
  rw [←finalv] at last
  have input:agree A out p:=fun i hi=>(original i (hi.trans_le hA)).trans (saved i hi)
  simp only [program,Family.rows,rows_append]
  refine ⟨?_,?_,pin_freeze x y q out H C A pins_ original hH,last⟩
  · intro i hi j hj;obtain ⟨room,word⟩:=gr i hi j hj
    exact ⟨room.trans_le (hA.trans hH),(input _ room).trans word⟩
  · intro i hi;exact (input _ (hi.trans_le (uv ▸ uA))).trans (kept i hi)

end Paper7.NativeGraphProgram
#print axioms Paper7.NativeGraphProgram.complete
