import Paper7.AlgebraPermissionCompanionPhysical
import Paper7.AlgebraPermissionCompanionPolynomial

/-! Uniformly for all actual positive-degree monic polynomials, the
same fixed bit machine uses their canonical quotient power basis. -/
namespace Paper7.PermissionCompanionCanonical
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision NativeFinite
  PermissionCompanionSource PermissionCompanionCombined PermissionCoordinateMachine PermissionCoordinateJet
  PermissionCompanionPolynomial MainReconstruction Polynomial
open scoped Polynomial

theorem original:
    ∃C h:ℕ,∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
      (q:Fin ell) (k:Fin (n+1)) (N:ℕ),w≤N → ell≤N → n+1≤N →
      ∀x y:Jet (NativeWords.Word (AdjoinRoot f) w) ell,∃t,t≤C*(N+1)^h ∧
        let F:=machineFamily
        let B:=basis f hm degree
        let xs:=file ell (entry B x) (entry B y) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let R:=run F.machine (F.boot (params w ell n q k) (memory xs)) t
        let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (5+F.recordPrinter.scratch)).slot 3) z 0
        xs.length=w*(2*(ell*(n+1))+(n+1)) ∧
        view out (answer w ell (n+1) q) w=encode w (coord B w (readJet ell q (x*y)) k) ∧
        F.machine.table[code (read R)]=none:=by
  let F:=machineFamily
  obtain ⟨C,h,hw⟩:=F.physical;refine ⟨C,h,?_⟩
  intro w ell n f hm degree q k N hw' hl he x y
  let B:=basis f hm degree;let a:=AdjoinRoot.root f
  let u:=coeffs f (n:=n);let c:=TruncatedProbeMenu.reduce w∘u
  let v:=params w ell n q k;let xs:=file ell (entry B x) (entry B y) c
  have bound:∀j,v j≤N:=by
    intro j;fin_cases j <;> first | exact hw' | exact hl | exact (Nat.le_succ n).trans he | exact q.isLt.le.trans hl | exact k.isLt.le.trans he
  obtain ⟨t,ht,mem,halt⟩:=hw v N bound (memory xs)
  rw [show F.rows v=fullRows w ell n q k from PermissionCompanionCombined.actual v] at mem
  have val:=PermissionCompanionSource.evaluate ell q k q.isLt (entry B x) (entry B y) c
  have len:=(raw ell (entry B x) (entry B y) c).1
  refine ⟨t,ht,len,?_,halt⟩
  rw [funext mem]
  exact val.trans (congrArg (encode w) (PermissionCompanionPhysical.value_ B a u
    (powers f hm degree) (relation f hm degree) x y q k))

#print axioms original
end Paper7.PermissionCompanionCanonical
