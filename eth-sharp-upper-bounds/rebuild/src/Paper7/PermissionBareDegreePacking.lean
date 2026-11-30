import Paper7.AlgebraPermissionExposedAutomaticLayout

/-! The measured original source program uses the numerical first-fit
condition, independent of the particular proof of incidence degree.
This permits its use on the original graph with its nine literal ports. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionBareDegreePacking
open PermissionExposedAllocatedCore PermissionExposedAutomaticLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation
  PermissionExposedScheduleRun PermissionExposedMeasuredLayout PermissionExposedRawLayoutFile
  PermissionExposedPackingBits PermissionExposedVariableTest PermissionExposedFirstFit PermissionExposedBucketEndpoint
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionIndexedFile
open scoped Classical

theorem computed_with_source {n:ℕ} (F:CNF (Fin n)) (space:∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c) (three:∀c∈F,c.length≤3)
    (raw:ℤ→Bool) (known:Known F raw) (B M L N X H:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length)
    (nn:X.eval v=n) (hh:H.eval v=total F)
    (fence:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v) (nle:n≤N.eval v):
    let q:=bins_ F;let r:=slots_ F;let K:=total F;let es:=endpoint (q:=bins_ F) F
    let base:=(baseT N (highT X M H)).eval v;let out:=rows 0 raw ((family B M L N X H).rows v)
    (∀i<K,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*K*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<K,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)) ∧ agree (N.eval v) out raw:=by
  let U:=highT X M H;let Z:=lowT X M H;let A:=baseT N U;let S:=boundT U;let J:=liveT A H S
  let q:=bins_ F;let r:=slots_ F;let K:=total F;let s:=PermissionExposedGeometry.s F;let ports:=PermissionExposedGeometry.m F
  let g:=target B M L A X H;let mem:=rows 0 raw ((PermissionExposedScheduleFields.both N U Z S).rows v)
  have spec:=source_sizes F X M H v nn mm hh
  obtain ⟨prev,next_⟩:=run g s ports N U Z J v raw spec.1 spec.2
  have old:Known F mem:=known_below F raw mem known (N.eval v) (ll ▸ fence) prev
  let z:=extend (extend v q) r
  have lifted (T:Term d):T.up.up.eval z=T.eval v:=by simp only [z,Term.lifted]
  have qv:(ResidueSlices.index d).up.eval z=q:=by simp only [z,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have rv:(ResidueSlices.index (d+1)).eval z=r:=by simp only [z,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have late:N.eval v≤A.eval v:=enough N U v
  have correct:=PermissionExposedRawPacking.computed (q:=q) F three mem old B.up.up M.up.up L.up.up A.up.up X.up.up H.up.up
    (ResidueSlices.index d).up (ResidueSlices.index (d+1)) z ((lifted B).trans bb) ((lifted M).trans mm) ((lifted L).trans ll) ((lifted X).trans nn)
    ((lifted H).trans hh) qv (by rw [lifted,lifted];exact fence.trans late) (by rw [lifted,lifted,lifted];exact room.trans late)
    (by rw [lifted];exact nle.trans late) (rv.symm ▸ room_ F) (rv.symm ▸ space)
  have sv:S.eval v=6*PermissionExposedScheduleNumbers.limit s ports:=by
    rw [show S=(Term.constant 6).times U from rfl,Term.times_value,spec.2];rfl
  have qr:=both_fit s ports
  have cap_:A.eval v+cells K q r≤J.eval v:=by
    rw [show J=liveT A H S from rfl,range_,hh]
    exact Nat.add_le_add_left (increasing K q r _ (sv ▸ qr.1) (sv ▸ qr.2)) _
  have state_:agree (J.eval v) (rows 0 raw ((family B M L N X H).rows v)) (rows 0 mem (g.rows z)):=next_
  dsimp only
  constructor
  · intro i hi h hl c t ht
    apply (state_ _ ((Nat.add_lt_add_left (slot_inside K q r i h c.val t hi hl c.isLt ht) _).trans_le cap_)).trans
    simpa only [lifted,rv] using correct.1 i hi h hl c t (rv.symm ▸ ht)
  · refine ⟨?_,?_⟩
    · intro i hi c a
      apply (state_ _ ((Nat.add_lt_add_left (port_inside K q r i c a hi) _).trans_le cap_)).trans
      simpa only [lifted,rv] using correct.2.1 i hi c a
    · intro i hi
      have stable:=correct.2.2 i (by rw [lifted];exact hi.trans_le late)
      exact (state_ i ((hi.trans_le late).trans_le ((Nat.le_add_right ..).trans cap_))).trans (stable.trans (prev i hi))

theorem computed {n:ℕ} (F:CNF (Fin n)) (space:∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c) (three:∀c∈F,c.length≤3)
    (raw:ℤ→Bool) (known:Known F raw) (B M L N X H:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length)
    (nn:X.eval v=n) (hh:H.eval v=total F)
    (fence:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v) (nle:n≤N.eval v):
    let q:=bins_ F;let r:=slots_ F;let K:=total F;let es:=endpoint (q:=bins_ F) F
    let base:=(baseT N (highT X M H)).eval v;let out:=rows 0 raw ((family B M L N X H).rows v)
    (∀i<K,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*K*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<K,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  have both:=computed_with_source F space three raw known B M L N X H v bb mm ll nn hh fence room nle
  exact ⟨both.1,both.2.1⟩


open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedRawLayoutFile
  PermissionExposedBucketEndpoint PermissionExposedPackingBits PermissionExposedFirstFit
  PermissionExposedSourceFlags PermissionExposedMeasuredLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages ReductionLanguages
open scoped Classical Matrix

theorem with_source {n:ℕ} (F:CNF (Fin n)) (space:∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c) (three:∀c∈F,c.length≤3):
    let q:=bins_ F;let r:=slots_ F;let base:=address F;let k:=total F;let es:=endpoint (q:=bins_ F) F
    let out:=rows 0 (NativeBinary.memory (PermissionIndexedFile.write F)) (program.rows (dim F))
    (∀i<k,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*k*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<k,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)) ∧ Known F out:=by
  let v:=dim F;let z:=extend v (total F)
  let m:=NativeBinary.memory (PermissionIndexedFile.write F);let raw:=rows 0 m (cursor.rows v)
  have known:=from_source F three v ⟨rfl,rfl,rfl,rfl⟩
  have bv:B.up.eval z=width n F.length:=Term.lifted ..
  have mv:M.up.eval z=F.length:=Term.lifted ..
  have lv:L.up.eval z=(PermissionIndexedFile.write F).length:=Term.lifted ..
  have xv:X.up.eval z=n:=Term.lifted ..
  have nv:limit.up.eval z=limit.eval v:=Term.lifted ..
  have hv:h.eval z=total F:=by simp only [z,h,Preparation.ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have room:=limit_value v
  change limit.eval v=(PermissionIndexedFile.write F).length+(F.length+1)*((PermissionIndexedFile.write F).length+1)+(4*width n F.length+n+10) at room
  have result_:=computed_with_source F space three raw known B.up M.up L.up limit.up X.up h z bv mv lv xv hv
    (by rw [lv,nv,room];omega) (by rw [lv,bv,nv,room];omega) (by rw [nv,room];omega)
  have hit:=PermissionExposedOccurrenceCounter.picked F B M L selected v rfl rfl rfl
  rw [measured] at hit
  dsimp only
  change _ ∧ _
  simp only [program,Family.rows,rows_append,show dim F=v from rfl,hit]
  refine ⟨result_.1,result_.2.1,?_⟩
  exact known_below F raw _ known (limit.up.eval z)
    (by rw [nv,room];omega) result_.2.2

theorem evaluated {n:ℕ} (F:CNF (Fin n)) (space:∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c) (three:∀c∈F,c.length≤3):
    let q:=bins_ F;let r:=slots_ F;let base:=address F;let k:=total F;let es:=endpoint (q:=bins_ F) F
    let out:=rows 0 (NativeBinary.memory (PermissionIndexedFile.write F)) (program.rows (dim F))
    (∀i<k,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*k*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<k,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  have both:=with_source F space three
  exact ⟨both.1,both.2.1⟩

end Paper7.PermissionBareDegreePacking
#print axioms Paper7.PermissionBareDegreePacking.evaluated
