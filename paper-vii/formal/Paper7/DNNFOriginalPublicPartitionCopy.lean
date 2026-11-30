import Paper7.DNNFOriginalPublicFileSelection
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! A real block of copy rows moves the contiguous cutoff and prune bit
from the retained header to the end of the computed mark table. All
old fields and every reachability flag precede those writes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan

def windowMem (base : ℕ) (m : ℤ→Bool) (j : ℤ):Bool:=m ((base+j.toNat:ℕ):ℤ)
theorem window_at (base : ℕ) (m : ℤ→Bool) (j : ℕ):windowMem base m j=m (base+j:ℕ):=by simp [windowMem]

theorem actual_limit {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D old):
    markLimit (p.values v) g=(markEnd p).eval v:=by rw [mark_end B,upper_eq B];rfl

theorem flag_inside {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D old) (i : Fin g):
    flagPos (p.values v) g i.val<(markEnd p).eval v:=by
  rw [mark_end B,upper_eq B]
  have room:=Cuboid.inside (p.end_.eval v+g*(6*p.bound.eval v)) g (g+1) 1 D.root.val (i.val+1) 0 D.root.isLt (by omega) (by decide)
  rw [index_mark,Nat.mul_one,B.root] at room;exact room

theorem carry_marked {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} {e : V≃Fin m}
    (M:Marked (p.values v) e D old) (small:addressWidth m<p.bound.eval v) (same:agree ((markEnd p).eval v) old out):
    Marked (p.values v) e D out:=by
  have cap:(endGates p).eval v≤(markEnd p).eval v:=by rw [mark_end M.toGateMemory];exact Nat.le_add_right ..
  refine ⟨M.toGateMemory.transfer small (fun i hi=>same i (hi.trans_le cap)),?_⟩
  intro i;exact (same _ (flag_inside M.toGateMemory i)).symm.trans (M.flags i)

theorem partition_copied {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} {count : ℕ} {e : V≃Fin count}
    (M:Marked (p.values v) e D old) (small:addressWidth count<p.bound.eval v)
    (H src : ℕ) (mem : ℤ→Bool) (data:Flat.Corresponds (H+·) mem old)
    (separate:src+p.a.eval v+2≤H) (end_:cut<2^(p.a.eval v+1))
    (word_:∀j<p.a.eval v+1,mem (src+j:ℕ)=cut.testBit j) (flag:mem (src+(p.a.eval v+1):ℕ)=mode):
    let c:=(markEnd p).eval v
    let out:=rows 0 mem (NativeBinary.copyRows (p.a.eval v+2) src (H+c))
    Partition (p.values v) c cut mode e D (windowMem H out):=by
  let a:=p.a.eval v
  let c:=(markEnd p).eval v
  let out:=rows 0 mem (NativeBinary.copyRows (a+2) src (H+c))
  have exact_:=NativeBinary.copy_value (a+2) src (H+c) mem (Or.inl (by dsimp only [a];omega))
  rw [NativeBinary.view_ofFn,NativeBinary.view_ofFn,List.ofFn_inj] at exact_
  have copied (j : ℕ) (hj:j<a+2):windowMem H out (c+j:ℕ)=mem (src+j:ℕ):=by
    rw [window_at,←Nat.add_assoc];exact congrFun exact_ ⟨j,hj⟩
  have prior:agree c old (windowMem H out):=by
    intro j hj;rw [window_at]
    exact (data j).symm.trans (NativeBinary.copy_other (a+2) src (H+c) (H+j) mem (Or.inl (by omega))).symm
  refine ⟨carry_marked M small prior,(actual_limit M.toGateMemory).le,?_,end_,?_,?_⟩
  · exact M.arity ▸ small
  · intro j hj;exact (copied j (by change j<a+1 at hj;omega)).trans (word_ j hj)
  · change windowMem H out (c+a+1:ℕ)=mode
    rw [Nat.add_assoc];exact (copied (a+1) (by omega)).trans flag

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.partition_copied
