import Paper7.WordMemoryCachedAIGRows
import Paper7.WordMultiTapePublicTests
import Paper7.WordMultiTapeRowTemplate

/-! Public raw input addressing for the false node and every input atom
of the original comparator. Input banks may have independent signs. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open Std Std.Sat MultiTape MultiTape.Flat MultiTape.Interpreter
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def copied (d : ℕ) (s : Sig):=binaryRow d (fun b _=>b) s s
def source (w L R : ℕ) (u v : Bool) (j : ℕ):Sig:=
  if j<w then ⟨L+j,u⟩ else ⟨R+(j-w),v⟩

theorem atom_list (n base : ℕ) (p : ℕ→Sig):
    addressed (fun a:Fin n=>p a.val) base 0 (atomGraph n).nodes.toList=
      constantRow base false::(List.range n).map (fun j=>copied (base+(j+1)) (p (n-1-j))):=by
  simp only [atomGraph,List.toList_toArray,addressed,List.mapIdx_cons,Nat.zero_add]
  apply congrArg (List.cons (constantRow base false))
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp only [List.getElem_mapIdx,List.getElem_map,List.getElem_reverse,List.length_ofFn,List.getElem_ofFn,
      List.getElem_range,id_eq,rowOf,copied]

def offset (a : Term k) (j : ℕ):=a.plus (.constant j)
def bitCopy (dst r : Term k) (neg : Bool):Family k:=
  .gate r r dst (mask (fun a b=>(fun x _ : Bool=>x) (xor a neg) (xor b neg)))

theorem bitCopy_rows (d s : Term k) (neg : Bool) (v : Fin k→ℕ):
    (bitCopy d s neg).rows v=[copied (d.eval v) ⟨s.eval v,neg⟩]:=rfl

def atomEntry (w L R dst j : Term k) (un vn : Bool):Family k:=
  let id_:=(w.plus w).minus (offset j 1)
  .branch ((offset id_ 1).minus w) (.constant 0)
    (bitCopy (dst.plus (offset j 1)) (L.plus id_) un)
    (bitCopy (dst.plus (offset j 1)) (R.plus (id_.minus w)) vn)

theorem atom_entry (w L R d j : Term k) (un vn : Bool) (v : Fin k→ℕ):
    (atomEntry w L R d j un vn).rows v=
      [copied (d.eval v+(j.eval v+1)) (source (w.eval v) (L.eval v) (R.eval v) un vn
        (w.eval v+w.eval v-1-j.eval v))]:=by
  rw [atomEntry,Family.rows]
  simp only [offset,Term.plus,Term.minus,Term.eval,Bin.eval,bitCopy_rows]
  have eq:w.eval v+w.eval v-(j.eval v+1)=w.eval v+w.eval v-1-j.eval v:=by omega
  rw [eq];unfold source;split <;>split <;>first | rfl | omega

def initial (w L R dst : Term k) (un vn : Bool):Family k:=
  .seq (.gate (.constant 0) (.constant 0) dst (mask (fun _ _=>false)))
    (.each (w.plus w) (atomEntry w.up L.up R.up dst.up index un vn))

theorem initial_rows (w L R d : Term k) (un vn : Bool) (v : Fin k→ℕ):
    (initial w L R d un vn).rows v=
      addressed (fun a:Fin (w.eval v+w.eval v)=>source (w.eval v) (L.eval v) (R.eval v) un vn a)
        (d.eval v) 0 (atomGraph (w.eval v+w.eval v)).nodes.toList:=by
  rw [atom_list]
  simp only [initial,Family.rows,Term.plus,Term.eval,Bin.eval,atom_entry,Term.lifted,index_value]
  change constantRow (d.eval v) false :: _=constantRow (d.eval v) false :: _
  congr 1
  exact List.flatMap_pure_eq_map ..

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.initial_rows
