import Paper7.NativeDfsLagrangeSamples
import Paper7.NativeDfsProbeSequence

noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeBinary FinitePrecision NativeDfsRing WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open scoped Polynomial

def tableAt (w ell e N:Term k):Term k:=(NativeJetStore.sizeT w ell e).times N
def bankAt (w ell e N:Term k):Term k:=(tableAt w ell e N).plus (w.times ((e.times e).times e))
def dataAt (w ell e N:Term k):Term k:=placeT (NativeJetStore.sizeT w ell e) (bankAt w ell e N) (offset N 2)
def prepare (w ell n N:Term k):Family k:=
  let e:=offset n 1;let t:=tableAt w ell e N;let b:=bankAt w ell e N
  .seq (companion w n t b) (.seq (NativeDfsProbe.probes N w ell e b) (copyTemplate t (.constant 0) (dataAt w ell e N)))

theorem prefix_node (f:TruncatedProbeMenu.Base[X]) (n w ell N d i:ℕ) (y:ℕ→AlgebraWord f w ell) (hi:i<N+2):
    let x:=NativeDfsProbe.node f (n+1) w ell
    model (n+1) w ell N d x y i=x (NativeDfsProbe.label i):=by
  obtain ⟨z,o⟩:=NativeDfsProbe.small_nodes f n w ell
  dsimp only
  cases i with
  | zero=>simp only [zero_model,NativeDfsProbe.label,show (0:ℕ)≠1 by decide,if_false,Nat.zero_sub,z]
  | succ i=>cases i with
    | zero=>exact (one_model ..).trans o.symm
    | succ a=>
      have eq:a+1+1=2+a:=by omega
      rw [eq,x_model _ _ _ _ _ _ _ _ (by omega)]
      simp only [NativeDfsProbe.label,if_neg (by omega:2+a≠1),Nat.add_sub_cancel_left]

theorem seeded (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell nt total d:Term h) (v:Fin h→ℕ) (dim:nt.eval v=n) (room:total.eval v≤2^(n+1))
    (y:ℕ→AlgebraWord f (w.eval v) (ell.eval v)):
    let N:=total.eval v;let e:=offset nt 1;let b:=bankAt w ell e total;let t:=tableAt w ell e total
    let x:=NativeDfsProbe.node f (n+1) (w.eval v) (ell.eval v)
    let out:=rows 0 (memory (source f hm deg N y)) ((prepare w ell nt total).rows v)
    tableHolds out (n+1) (t.eval v) (table (n:=n) f (w.eval v)) ∧
      State f hm deg (w.eval v) (ell.eval v) (b.eval v) (base N) out (model (n+1) (w.eval v) (ell.eval v) N (d.eval v) x y):=by
  let N:=total.eval v;let W:=w.eval v;let L:=ell.eval v;let E:=n+1;let e:=offset nt 1
  let S:=NativeJetStore.size W L E;let t:=tableAt w ell e total;let b:=bankAt w ell e total
  let T:=S*N;let B:=T+W*(E*E*E);let A:=place S B (N+2)
  let m:=memory (source f hm deg N y);let u:=rows 0 m (PermissionCompanionTable.tableRows W n T B)
  let mid:=rows 0 u ((NativeDfsProbe.probes total w ell e b).rows v)
  let out:=rows 0 mid (copyRows T 0 A);let x:=NativeDfsProbe.node f E W L
  have en:e.eval v=E:=congrArg (·+1) dim
  have ss:(NativeJetStore.sizeT w ell e).eval v=S:=by simp only [NativeJetStore.sizeT,Term.times_value,en];rfl
  have tt:t.eval v=T:=by rw [show t=(NativeJetStore.sizeT w ell e).times total from rfl,Term.times_value,ss]
  have bb:b.eval v=B:=by change t.eval v+(w.times ((e.times e).times e)).eval v=_;simp only [Term.times_value,tt,en];rfl
  have aa:(dataAt w ell e total).eval v=A:=by
    change b.eval v+((NativeJetStore.sizeT w ell e).times (offset total 2)).eval v=_
    rw [bb,Term.times_value,ss];rfl
  have file_:=source_fields f hm deg N y
  have table_:=made_table f T m file_.2.2
  have points:=NativeDfsProbe.probed f hm deg total w ell e b v u en room
  rw [bb] at points
  have tb:T≤B:=Nat.le_add_right ..
  have ba:B≤A:=Nat.le_add_right ..
  have prev:∀j:ℕ,j<A → out j=mid j:=fun j hj=>copy_other T 0 A j mid (Or.inl hj)
  have src:∀j:ℕ,j<T → mid j=m j:=fun j hj=>(points.1 j (hj.trans_le tb)).trans (table_.1 j hj)
  have tab:tableHolds out E T (table (n:=n) f W):=table_keep _ u out (fun j hj=>(prev j (hj.trans_le ba)).trans (points.1 j hj)) le_rfl table_.2
  have action:rows 0 m ((prepare w ell nt total).rows v)=out:=by
    rw [prepare,Family.rows,Family.rows,companion_rows,copy_template,rows_append,rows_append,tt,bb,aa,dim];rfl
  dsimp only;rw [show rows 0 (memory (source f hm deg (total.eval v) y)) ((prepare w ell nt total).rows v)=out from action]
  refine ⟨tt ▸ tab,?_⟩;intro i hi
  change i<base N at hi
  rw [bb]
  by_cases head_:i<N+2
  · have val_:=points.2 i head_
    rw [prefix_node f n W L N (d.eval v) i y head_]
    exact unchanged f hm deg _ prev (inside S B i (N+2) head_) val_
  · let j:=i-(N+2);have ji:i=2+N+j:=by dsimp only [j];omega
    have bound:j<N:=by unfold base at hi;omega
    have dest:place S B i=A+S*j:=by dsimp [A,place];rw [ji];ring
    rw [show model E W L N (d.eval v) x y i=y j from ji ▸ y_model E W L N (d.eval v) x y j bound,dest]
    have room_:S*j+S≤T:=NativeHermiteMachine.before S j N bound
    have all_:=copy_value T 0 A mid (Or.inl (by omega))
    have local_:=subview out mid A 0 T all_ (S*j) S room_
    rw [Nat.zero_add] at local_
    apply block_input f hm deg
    exact local_.trans ((below_view m mid T _ S src room_).trans (NativeJetArrayFile.represented f hm deg m (S*j) (y j) (file_.2.1 j bound)))
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.seeded
