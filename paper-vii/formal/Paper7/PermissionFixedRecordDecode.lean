import Paper7.PermissionFixedRecordBytes
import Paper7.PermissionFixedRecordGroup

/-! The raw opcode and the two original pointer fields are loaded on
the same tape before emitting the exact four phased ordinary clauses. -/
namespace Paper7.PermissionFixedRecordDecode
open PermissionRecordChunks PermissionFixedPhaseBytes PermissionFixedGateNumbers PermissionFixedRecordGate PermissionFixedRecordGroup
open CircuitLanguages.Preparation ExplicitGate NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def withTag (B H w i X Y phase base:Term d):Chunk d:=
  .pick (.constant 1) (.constant 3) base (size_ B)
    (four B.up H.up w.up i.up X.up Y.up phase.up base.up index)
def withY (B H w i X phase base C limit:Term d):Chunk d:=
  .pick (C.minus (.constant 1)) limit ((base.plus (.constant 6)).plus C) (size_ B)
    (withTag B.up H.up w.up i.up X.up index phase.up base.up)
def withX (B H w i phase base C limit:Term d):Chunk d:=
  .pick (C.minus (.constant 1)) limit (base.plus (.constant 6)) (size_ B)
    (withY B.up H.up w.up i.up index phase.up base.up C.up limit.up)
theorem loaded (B H w i phase base C limit:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ) (o:Record)
    (data_:PermissionFixedRecordBytes.Data m N (base.eval v) (C.eval v) o)
    (pos:0<C.eval v) (bound:limit.eval v≤2^C.eval v) (small:o.x<limit.eval v ∧ o.y<limit.eval v)
    (fits:∀u∈[path (w.eval v) (i.eval v) o.x,path (w.eval v) (i.eval v) o.y,w.eval v+i.eval v],
      u*(H.eval v+1)+phase.eval v+12<2^B.eval v):
    Spells m N (withX B H w i phase base C limit) v
      (rows_ (B.eval v) (stamp (H.eval v) (phase.eval v) (group_ (w.eval v) (i.eval v) o))):=by
  let V:=extend v o.x;let U:=extend V o.y;let T:=extend U (tag o)
  have up (a:Term d):a.up.eval V=a.eval v:=Term.lifted ..
  have u2 (a:Term (d+1)):a.up.eval U=a.eval V:=Term.lifted ..
  have u3 (a:Term (d+2)):a.up.eval T=a.eval U:=Term.lifted ..
  have x_:(index (k:=d)).eval V=o.x:=index_value ..
  have y_:(index (k:=d+1)).eval U=o.y:=index_value ..
  have z_:(index (k:=d+2)).eval T=tag o:=index_value ..
  have price:(size_ B).eval v=4*(1+3*(B.eval v+2)):=by simp only [size_,Term.times_value,Term.plus,Term.eval,Bin.eval]
  have len_: (rows_ (B.eval v) (stamp (H.eval v) (phase.eval v) (group_ (w.eval v) (i.eval v) o))).length=(size_ B).eval v:=
    (body_size ..).trans price.symm
  have gt:tag o<3:=by unfold tag;split <;> (first | decide | split <;> decide)
  have win:=data_.within
  have cube:=assembled B.up.up.up H.up.up.up w.up.up.up i.up.up.up index.up.up index.up phase.up.up.up base.up.up.up index T m N o
    (by simp only [u3,u2,x_,y_,z_,and_self]) (by rw [u3,u2,up];omega)
    (by rw [u3,u2,up];exact data_.truth_) (by simpa only [u3,u2,up] using fits)
  simp only [u3,u2,up] at cube
  have szY:(size_ B.up.up).eval U=(size_ B).eval v:=by simp only [size_,Term.times_value,Term.plus,Term.eval,Bin.eval,u2,up]
  have szX:(size_ B.up).eval V=(size_ B).eval v:=by simp only [size_,Term.times_value,Term.plus,Term.eval,Bin.eval,up]
  have tagged:=Spells.pick (raw:=m) (N:=N) (.constant 1) (.constant 3) base.up.up (size_ B.up.up) _ U (tag o)
    (by rw [u2,up];change base.eval v+(1+1)≤N;omega) (by decide:3≤2^(1+1)) gt
    (by rw [u2,up];exact data_.arity) cube (len_.trans szY.symm)
  have width_:(C.minus (.constant 1)).eval v+1=C.eval v:=by change C.eval v-1+1=_;omega
  have wY:(C.up.minus (.constant 1)).eval V+1=C.eval v:=by change C.up.eval V-1+1=_;rw [up];omega
  have ay:((base.up.plus (.constant 6)).plus C.up).eval V=base.eval v+6+C.eval v:=by change base.up.eval V+6+C.up.eval V=_;rw [up,up]
  have sy:=Spells.pick (raw:=m) (N:=N) (C.up.minus (.constant 1)) limit.up ((base.up.plus (.constant 6)).plus C.up) (size_ B.up) _ V o.y
    (by rw [ay,wY];omega) (by rwa [up,wY]) (by rw [up];exact small.2)
    (by rw [ay,wY];exact data_.second) tagged (len_.trans szX.symm)
  apply Spells.pick (x:=o.x) (p:=withY B.up H.up w.up i.up index phase.up base.up C.up limit.up)
  · rw [width_];change base.eval v+6+C.eval v≤N;omega
  · rwa [width_]
  · exact small.1
  · rw [width_];exact data_.first
  · exact sy
  · exact len_
#print axioms loaded
end Paper7.PermissionFixedRecordDecode
