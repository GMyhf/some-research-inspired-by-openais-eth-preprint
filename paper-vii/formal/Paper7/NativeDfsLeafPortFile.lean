import Paper7.NativeDfsLeafPorts
import Paper7.NativePhysicalObservations
import Paper7.NativePhysicalStreamFile

noncomputable section
namespace Paper7.NativeDfsLeaf
open NativeDfsNetwork.PortWords NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTrial
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def values (E V B q:ℕ):Fin 4→ℕ:=![E,V,B,q]
def data (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X σ:Fin E→Bool):List Bool:=rawEdges x y Y X++List.ofFn σ
def baseT:Term 4:=(Term.var 0).times (((Term.var 1).plus (.var 2)).plus (.constant 3))
def boundT:Term 4:=(((baseT.plus (.var 0)).plus (.var 1)).plus (.var 2)).plus (.constant 1)
def inner (r:Bool):Plan 6:=
  let n:Term 6:=(Term.var (k:=4) 0).up.up;let vw:Term 6:=index.up;let cw:Term 6:=index
  collect r baseT.up.up boundT.up.up (.constant 0) (spinsAt n vw cw) n vw cw (Term.var (k:=4) 3).up.up
def printPorts (r:Bool):Plan 4:=
  chooseWidth baseT boundT (.var 1) (chooseWidth baseT.up boundT.up (Term.var (k:=4) 2).up (inner r))

theorem output (r:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X σ:Fin E→Bool) (q:ℕ)
    (owner:q<(if r then B else V)):
    let v:=values E V B q;let m:=rows 0 (memory (data x y Y X σ)) ((PermissionExposedPublicPowers.family baseT boundT).rows v)
    text_ (boundT.eval v) m ((PermissionExposedPublicPowers.top baseT boundT).eval v) (printPorts r) v=
      selected r x y q σ:=by
  let v:=values E V B q;let w:=extend (extend v V.size) B.size;let xs:=rawEdges x y Y X;let bits:=List.ofFn σ
  let N:=E*(V+B+3);let U:=N+E+V+B+1;let C:=(PermissionExposedPublicPowers.top baseT boundT).eval v
  let m:=rows 0 (memory (xs++bits)) ((PermissionExposedPublicPowers.family baseT boundT).rows v)
  have bv:baseT.eval v=N:=by change ((Term.var 0).times _).eval v=N;rw [Term.times_value];rfl
  have uv:boundT.eval v=U:=by change baseT.eval v+E+V+B+1=U;rw [bv]
  obtain ⟨grid,keep⟩:=power_grid baseT boundT v (memory (xs++bits))
  have Uv:V<U:=by dsimp only [U];omega
  have Ub:B<U:=by dsimp only [U];omega
  have Ue:E≤U:=by dsimp only [U];omega
  have a_:baseT.up.up.eval w=N:=by simp only [w,Term.lifted,bv]
  have u_:boundT.up.up.eval w=U:=by simp only [w,Term.lifted,uv]
  have rV:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
  have rB:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
  have room:xs.length+E≤N:=by
    have t:=Nat.mul_le_mul_left E (show V.size+B.size+3≤V+B+3 by omega)
    rw [raw_size];change E*(V.size+B.size+2)+E≤N
    exact (Nat.mul_succ E (V.size+B.size+2)).symm.le.trans t
  have cap:N≤C:=by
    change N≤baseT.eval v+_;rw [bv];exact Nat.le_add_right ..
  have unchanged_:∀j:ℕ,j<N → m j=memory (xs++bits) j:=fun i hi=>keep i (bv ▸ hi)
  have whole:view m 0 (xs++bits).length=xs++bits:=by
    apply (below_view _ _ N _ _ unchanged_ ?_).trans (memory_view _)
    simpa only [List.length_append,List.length_ofFn,Nat.zero_add,bits] using room
  obtain ⟨original,assign⟩:=view_split m 0 xs bits whole
  have assigned:∀i:Fin E,m (xs.length+i.val:ℕ)=σ i:=by
    apply view_field m xs.length E σ
    simpa only [bits,List.length_ofFn,Nat.zero_add] using assign
  have n:((Term.var (k:=4) 0).up.up).eval w=E:=by simp only [w,Term.lifted];rfl
  have widths:index.up.eval w=V.size ∧ index.eval w=B.size:=by simp only [w,Term.lifted,index_value,true_and]
  have where_:(spinsAt (Term.var (k:=4) 0).up.up index.up index).eval w=xs.length:=by
    rw [spinsAt,Term.times_value,n,raw_size];change E*(_+_+2)=_;rw [widths.1,widths.2]
  have own:((Term.var (k:=4) 3).up.up).eval w=q:=by simp only [w,Term.lifted];rfl
  have stream:=collected r baseT.up.up boundT.up.up (.constant 0) (spinsAt (Term.var (k:=4) 0).up.up index.up index)
    (Term.var (k:=4) 0).up.up index.up index (Term.var (k:=4) 3).up.up w m C x y Y X σ
    (by simpa only [w,Term.lifted] using grid) widths (own ▸ owner) n
    (by rw [u_];exact max_le (max_le Uv.le Ub.le) (max_le (rV.trans Uv.le) (rB.trans Ub.le)))
    (u_ ▸ Ue) (by change 0+xs.length≤C;omega) original (by rw [where_];omega) (where_ ▸ assigned)
  have left_:=choose_width baseT boundT (.var 1) (chooseWidth baseT.up boundT.up (Term.var (k:=4) 2).up (inner r))
    v m C grid (uv ▸ Uv)
  have right_:=choose_width baseT.up boundT.up (Term.var (k:=4) 2).up (inner r) (extend v V.size) m C
    (by simpa only [Term.lifted] using grid) (by rw [Term.lifted,Term.lifted,uv];exact Ub)
  dsimp only;apply left_.trans;apply right_.trans
  simpa only [w,own,Term.lifted] using stream

theorem ordinary (side:Bool):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃P e:ℕ,PrintsWithin D o f (fun l=>P*(l+1)^e) ∧
    ∀(E V B q:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X σ:Fin E→Bool),q<(if side then B else V) →
    Fields.bits (f (RawFamily.binarySource (by decide:4≤252) (values E V B q) (data x y Y X σ)))=selected side x y q σ:=by
  obtain ⟨D,o,f,P,e,fee,prints⟩:=physical (by decide:4≤252) (PermissionExposedPublicPowers.family baseT boundT)
    (printPorts side) boundT (PermissionExposedPublicPowers.top baseT boundT)
  refine ⟨D,o,f,P,e,fee,?_⟩;intro E V B q x y Y X σ own
  exact (prints _ _ (Nat.zero_lt_succ _)).trans (output side x y Y X σ q own)
end Paper7.NativeDfsLeaf
#print axioms Paper7.NativeDfsLeaf.ordinary
