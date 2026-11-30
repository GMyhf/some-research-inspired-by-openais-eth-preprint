import Paper7.DNNFOriginalPublicGateDirectory
import Paper7.DNNFOriginalPhysicalGrowth

/-! Every gate field is assembled on an actual, contiguous data tape.
The time and mask loops enumerate normalized nodes and assignment rows.
All data-dependent child indices are read from the earlier source banks. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

def span (p : Ports (Term d)) := (Term.constant 30).times p.bound
def grid (p : Ports (Term d)):Cuboid.Grid d:=⟨p.end_,p.n,p.r,span p⟩
def endGates (p : Ports (Term d)):=p.end_.plus (p.n.times (p.r.times (span p)))
def gateGrid (p : Ports (Term d)):Family d:=
  (Cuboid.table (grid p) (dispatch p.up.up.up (Cuboid.tick d) (Cuboid.level d) directory (Cuboid.column d))).compile (endGates p)

def model (P : RecordPlan Bool a w) (K i k j : ℕ):Bool:=
  if t:i<P.layout.count then
    if r:k<2^w then lookup K (fun z q=>(template z q).value (atomValue P ⟨i,t⟩ ⟨k,r⟩)) directory j else false
  else false

theorem gate_grid {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P old):
    let out:=rows 0 old ((gateGrid p).rows v)
    (∀i<p.n.eval v,∀k<p.r.eval v,∀j<30*p.bound.eval v,
      out (Cuboid.index (p.end_.eval v) (p.r.eval v) (30*p.bound.eval v) i k j)=model P (p.bound.eval v) i k j) ∧
    agree (p.end_.eval v) out old:=by
  let E:=grid p
  have space:Cuboid.stop E v=(endGates p).eval v:=by
    simp only [E,grid,endGates,Cuboid.stop,Term.eval,Term.plus,Bin.eval,Term.times_value]
  have run_:=Cuboid.independent E (dispatch p.up.up.up (Cuboid.tick d) (Cuboid.level d) directory (Cuboid.column d)) v
    (endGates p) old (model P (p.bound.eval v)) space.le (by
      intro mem saved i hi k hk j _
      let iv:Fin P.layout.count:=⟨i,hi.trans_eq D.nodes⟩
      let kv:Fin (2^w):=⟨k,hk.trans_eq D.masks⟩
      let ev:=Cuboid.env v i k j
      have sel:=Cuboid.selections v i k j
      have value_:=dispatch_value (((D.up i).up k).up j) (Cuboid.tick d) (Cuboid.level d) iv kv sel.1 sel.2.1 directory (Cuboid.column d)
      change (dispatch _ _ _ _ _).Yields ev old (p.up.up.up.end_.eval ev)
        (lookup (p.up.up.up.bound.eval ev) (fun z q=>(template z q).value (atomValue P iv kv)) directory ((Cuboid.column d).eval ev)) at value_
      have en:p.up.up.up.end_.eval ev=p.end_.eval v:=Cuboid.raised p.end_ v i k j
      have bd:p.up.up.up.bound.eval ev=p.bound.eval v:=Cuboid.raised p.bound v i k j
      rw [en,bd,show (Cuboid.column d).eval ev=j from sel.2.2] at value_
      rw [model,dif_pos iv.isLt,dif_pos kv.isLt]
      exact later_bit _ _ old mem _ _ _ value_ saved (by change p.end_.eval v≤p.end_.eval v+_+_+_;omega))
  have wide:E.width.eval v=30*p.bound.eval v:=Term.times_value ..
  rw [wide] at run_;exact run_

def gatePos (q : Ports ℕ) (i k : ℕ) (z : Part) (c : Column) (j : ℕ) :=
  Cuboid.index q.end_ q.r (30*q.bound) i k (number z c*q.bound+j)

theorem typed_cell {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P old)
    (i : Fin P.layout.count) (k : Fin (2^w)) (z : Part) (q : GatePin a s) (hs:s≤P.layout.count*2^w*5):
    let mem:=rows 0 old ((gateGrid p).rows v)
    mem (gatePos (p.values v) i.val k.val z (Column.ofPin q) (digit q))=(cellFields i k z q).run (pins P) ():=by
  let K:=p.bound.eval v
  let c:=Column.ofPin q
  let b:=number z c
  have hit:=has_field z c
  have idx:b<30:=by rw [←directory_size];exact (List.getElem?_eq_some_iff.mp hit).choose
  have siz:=size_bounds D
  have small:digit q<K:=by
    cases q with
    | label j=>exact j.isLt.trans siz.2.2.2.1
    | child _ j=>exact j.isLt.trans_le ((addr_linear _).trans (hs.trans siz.2.2.2.2.le))
    | _=>exact Nat.zero_lt_of_lt siz.1
  have fit:b*K+digit q<30*K:=by
    have step:=Nat.mul_le_mul_right K (Nat.succ_le_of_lt idx)
    rw [Nat.succ_mul] at step;omega
  have out:=(gate_grid D).1 i.val (i.isLt.trans_eq D.nodes.symm) k.val (k.isLt.trans_eq D.masks.symm) (b*K+digit q) fit
  rw [model,dif_pos i.isLt,dif_pos k.isLt,lookup_at K _ directory b (z,c) hit _ small,pin_query,template_reference] at out
  exact out

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.typed_cell
