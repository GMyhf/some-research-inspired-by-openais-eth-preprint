import Paper7.AlgebraPermissionExposedRankRun

/-! Reading every variable, preparing the one-hot rank table, and
evaluating its complete grid leave every preceding original clause
cursor available to the eventual query emitter. -/
namespace Paper7.PermissionExposedSourceState
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedInputCursor
  PermissionExposedVariableTest PermissionExposedVerdictArray PermissionExposedSourceFlags CNFCloning
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
open scoped Matrix Classical

theorem retained {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let m:=NativeBinary.memory (write F)
    agree (limit.eval v) (rows 0 m (PermissionExposedSourceFlags.family.rows v)) (rows 0 m (cursor.rows v)):=by
  obtain ⟨bb,mm,ll,nn⟩:=dims
  let m:=NativeBinary.memory (write F);let raw:=rows 0 m (cursor.rows v)
  have known:=from_source F three v ⟨bb,mm,ll,nn⟩
  let N:=limit.eval v
  have bound:=limit_value v
  change N=_ at bound
  have cap:L.eval v+(F.length+1)*(L.eval v+1)≤N:=by change v 2+(F.length+1)*(v 2+1)≤N;rw [←mm];omega
  have room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N:=by change v 2+4+3*(v 0+1)+1+v 0≤N;omega
  have nmax:n≤N:=by omega
  have ee:=PermissionExposedEmptyScan.computed F raw known B M L limit limit v bb mm ll cap le_rfl
  let first_:=rows 0 raw (empty.rows v)
  obtain ⟨_,save⟩:=ee raw (fun _ _=>rfl)
  have fits:N≤flags.eval v:=by change N≤N+1;omega
  have old:agree N first_ raw:=fun j hj=>save j hj
  let target:=PermissionExposedCountShift.unused F
  have each_:∀i<X.eval v,Works N test (nth flags) (extend v i) raw (target i):=by
    intro i hi
    let a:Fin n:=⟨i,hi.trans_eq nn⟩
    let e:=extend v i
    have zz:(ResidueSlices.index 4).eval e=i:=by simp only [e,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have nv:limit.up.eval e=N:=Term.lifted ..
    have after:limit.up.eval e≤(nth flags).eval e:=by rw [nv,nth_value];omega
    have h:=PermissionExposedSourceScan.computed F three raw known B.up M.up L.up limit.up (ResidueSlices.index 4) (nth flags) e a
      ((Term.lifted ..).trans bb) ((Term.lifted ..).trans mm) ((Term.lifted ..).trans ll) zz
      (by rwa [Term.lifted,nv]) (by rwa [Term.lifted,Term.lifted,nv]) (by rw [zz,nv];exact (hi.trans_eq nn).le.trans nmax) after
    rw [nv] at h
    have q:=negated N (nth flags) _ e raw _ h
    have eq:(!(decide (a∈Set.range (owner F))))=target i:=by
      dsimp only [target,PermissionExposedCountShift.unused];rw [dif_pos a.isLt]
      by_cases yes:a∈Set.range (owner F) <;> simp [a,yes]
    exact eq ▸ q
  obtain ⟨_,keep⟩:=PermissionExposedVerdictArray.computed N X flags test v raw target fits each_ first_ old
  simp only [PermissionExposedSourceFlags.family,Family.rows,rows_append]
  intro i hi;exact (keep i (hi.trans_le fits)).trans (save i hi)

theorem known_after {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    Known F (rows 0 (NativeBinary.memory (write F)) (PermissionExposedSourceFlags.family.rows v)):=by
  have known:=from_source F three v dims
  have saved:=retained F three v dims
  have ll:=dims.2.2.1;have mm:=dims.2.1;have fence:=limit_value v
  constructor
  · intro i hi;exact (known.1 i hi).trans (saved _ (by omega)).symm
  · intro c hc s hs
    have room:=Cuboid.inside (write F).length (F.length+1) 1 ((write F).length+1) c 0 s (by omega) (by decide) (by omega)
    rw [Nat.one_mul] at room
    have top:(write F).length+(F.length+1)*((write F).length+1)≤limit.eval v:=by rw [←ll,←mm];omega
    exact (saved _ (room.trans_le top)).trans (known.2 _ hc _ hs)

#print axioms known_after
end Paper7.PermissionExposedSourceState
