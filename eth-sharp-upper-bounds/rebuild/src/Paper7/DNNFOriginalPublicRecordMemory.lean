import Paper7.DNNFOriginalPublicRecordSweep

/-! The four planes occupy adjacent persistent intervals on one
physical data tape. The fixed list of programs can be executed from
any larger prefix without altering the already verified source data. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

def planeList : List Plane:=[.coordinates,.labels,.kinds,.allowed]
def directory (g : Geometry d) (b : Term d) : List Plane→List (Plane×Term d)
  | []=>[] | p::ps=>(p,b)::directory g (p.end_ g b) ps
def fill (g : Geometry d) (b : Term d) : List Plane→Family d
  | []=>.empty | p::ps=>.seq (p.sweep g b) (fill g (p.end_ g b) ps)
def nextStart (g : Geometry d) (b : Term d) : List Plane→Term d
  | []=>b | p::ps=>nextStart g (p.end_ g b) ps

theorem Plane.saved {s : Shape (Fin m)} {F : CNF (Fin m)} (p : Plane) (g : Geometry d) (geo : Exact g v s F w)
    (b : Term d) (old mem : ℤ→Bool) (value_ : p.At g v s F w (b.eval v) old) (same:agree ((p.end_ g b).eval v) mem old) :
    p.At g v s F w (b.eval v) mem:=by
  intro i hi h hh j hj
  have inside:=Cuboid.inside (b.eval v) (g.rowTotal.eval v) (height w p) (widthOf (addressWidth m) (2^w) p) i h j hi hh hj
  obtain ⟨levels,cols⟩:=sizes p g geo
  have bound: b.eval v+g.rowTotal.eval v*(height w p*widthOf (addressWidth m) (2^w) p)=(p.end_ g b).eval v:=by
    simp only [Plane.end_,Term.plus,Term.eval,Bin.eval,Term.times_value,levels,cols]
  exact (same _ (inside.trans_eq bound)).trans (value_ i hi h hh j hj)

theorem planes_written {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (good : Proper s F w)
    (db : Banks g v s F w src orig) (b : Term d) (old : ℤ→Bool) (same : agree (g.afterEdges.eval v) orig old)
    (room:g.afterEdges.eval v≤b.eval v) (ps : List Plane):
    let out:=rows 0 old ((fill g b ps).rows v)
    agree (b.eval v) out old ∧ ∀p a,(p,a)∈directory g b ps→p.At g v s F w (a.eval v) out:=by
  induction ps generalizing b old with
  | nil=>exact ⟨fun _ _=>rfl,by intro p a h;cases h⟩
  | cons p ps ih=>
    let mid:=rows 0 old ((p.sweep g b).rows v)
    obtain ⟨prefix_,field⟩:=plane_run p g geo good db old same b room
    have next_:b.eval v≤(p.end_ g b).eval v:=Nat.le_add_right ..
    obtain ⟨kept,rest⟩:=ih (p.end_ g b) mid (fun i hi=>(same i hi).trans (prefix_ i (hi.trans_le room)).symm) (room.trans next_)
    simp only [fill,Family.rows,Flat.rows_append]
    refine ⟨fun i hi=>(kept i (hi.trans_le next_)).trans (prefix_ i hi),?_⟩
    intro f a h
    change (f,a)∈(p,b)::directory g (p.end_ g b) ps at h
    rcases List.mem_cons.mp h with first|later
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj first;exact Plane.saved _ g geo _ mid _ field kept
    · exact rest f a later

def Geometry.recordStart (g : Geometry d) : Plane→Term d
  | .coordinates=>g.afterEdges
  | .labels=>Plane.coordinates.end_ g g.afterEdges
  | .kinds=>nextStart g g.afterEdges [.coordinates,.labels]
  | .allowed=>nextStart g g.afterEdges [.coordinates,.labels,.kinds]

theorem positioned (g : Geometry d) (p : Plane) : (p,g.recordStart p)∈directory g g.afterEdges planeList:=by
  cases p <;> simp [Geometry.recordStart,planeList,directory,nextStart]

def Geometry.records (g : Geometry d):=Family.seq g.nameProgram (fill g g.afterEdges planeList)
def Geometry.afterRecords (g : Geometry d):=nextStart g g.afterEdges planeList

theorem all_planes {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (w : ℕ)
    (geo : Exact g v s F w) (good : Proper s F w) (old : ℤ→Bool)
    (raw : agree (8*g.size.eval v) old (NativeBinary.memory (bytes (PrefixFile.envelope s F w)))) :
    let mem:=rows 0 old (g.records.rows v)
    ∀p : Plane,p.At g v s F w ((g.recordStart p).eval v) mem:=by
  let orig:=rows 0 old (g.nameProgram.rows v)
  have db:=all_banks g v w geo good old raw
  have out:=planes_written g geo good db g.afterEdges orig (fun _ _=>rfl) le_rfl planeList
  simp only [Geometry.records,Family.rows,Flat.rows_append]
  exact fun p=>out.2 p _ (positioned g p)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.all_planes
