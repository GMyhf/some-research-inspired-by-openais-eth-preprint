import Paper7.AlgebraPermissionJetInverseCombined

/-! A genuine fixed deterministic multitape machine outputs every
word of the inverse of a public unit in a growing unramified
two-adic extension and growing truncated jet ring. -/
namespace Paper7.PermissionJetInverseMachine
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision MainReconstruction NativeFinite
  PermissionJetRingRegisters PermissionJetInverseCombined PermissionJetInverseRows PermissionCompanionPolynomial Polynomial
open scoped Polynomial
def params (w ell n:ℕ):Fin 3→ℕ:=![w,ell,n]
theorem original:
    ∃C h:ℕ,∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
      [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))] (N:ℕ),
      0<w → 0<ell → w≤N → ell≤N → n+1≤N →
      ∀x:AlgebraWord f w ell,IsUnit x → ∃t,t≤C*(N+1)^h ∧
        let F:=machineFamily
        let xs:=PermissionJetInverseSource.file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let R:=run F.machine (F.boot (params w ell n) (memory xs)) t
        let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+F.recordPrinter.scratch)).slot 3) z 0
        let inv:=PermissionCoordinateUnit.inverse x n w ell
        xs.length=w*(ell*(n+1)+(n+1)) ∧ x*inv=1 ∧
          (∀(q:Fin ell) (k:Fin (n+1)),view out (PermissionJetProductCell.slot w (result w ell n) (n+1) q k) w=
            encode w (coord (basis f hm degree) w (readJet ell q inv) k)) ∧ F.machine.table[code (read R)]=none:=by
  let F:=machineFamily
  obtain ⟨C,h,exec_⟩:=F.physical
  refine ⟨C,h,?_⟩;intro w ell n f hm degree _ N hw hl bw bl be x regular
  let v:=params w ell n;let xs:=PermissionJetInverseSource.file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have bound:∀i,v i≤N:=by intro i;fin_cases i <;> first | exact bw | exact bl | exact (Nat.le_succ n).trans be
  obtain ⟨t,ht,mem,halt⟩:=exec_ v N bound (memory xs)
  rw [show F.rows v=code_ w ell n from actual v] at mem
  obtain ⟨correct,val⟩:=PermissionJetInverseRows.unit f hm degree hw hl x regular
  refine ⟨t,ht,(output f hm degree x).1,correct,?_,halt⟩
  intro q k;rw [funext mem]
  exact (val q k q.isLt k.isLt).trans (congrArg (encode w) (component f hm degree _ q k))
#print axioms original
end Paper7.PermissionJetInverseMachine
