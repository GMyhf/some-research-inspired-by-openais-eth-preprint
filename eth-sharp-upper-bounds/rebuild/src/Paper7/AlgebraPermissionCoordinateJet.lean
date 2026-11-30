import Paper7.AlgebraPermissionCoordinateAlgebra
import Paper7.MainReconstruction

/-! Fixed-machine execution on the original truncated jet quotient.
The input coefficient arrays come directly from its retained
coordinates. The defining-polynomial structure table is read in full. -/
namespace Paper7.PermissionCoordinateJet
open MainReconstruction NativeFinite NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionCoordinateAlgebra PermissionCoordinateMachine PermissionCoordinateInput PermissionCoordinateGrid
  FinitePrecision Polynomial
open scoped Polynomial BigOperators
variable {A:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] {e:ℕ}
  (B:Module.Basis (Fin e) TruncatedProbeMenu.Base A)

noncomputable def entry {w ell:ℕ} (x:Jet (NativeWords.Word A w) ell) (r i:ℕ):Word w:=
  at_ (fun d:Fin ell=>at_ (coord B w (readJet ell d x)) i) r

theorem quotient {w ell:ℕ} (x y:Jet (NativeWords.Word A w) ell) (q:Fin ell) (k:Fin e):
    value e q k (entry B x) (entry B y) (constants B w)=coord B w (readJet ell q (x*y)) k:=by
  obtain ⟨X,rfl⟩:=AdjoinRoot.mk_surjective x
  obtain ⟨Y,rfl⟩:=AdjoinRoot.mk_surjective y
  change _=coord B w (readJet ell q (takeJet ell X*takeJet ell Y)) k
  rw [←map_mul,read_take,←product B X Y]
  unfold value
  apply Finset.sum_congr rfl;intro r hr
  have hq:r<ell:=(Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans_lt q.isLt
  have sub:q.val-r<ell:=(Nat.sub_le _ _).trans_lt q.isLt
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  change (entry B (takeJet ell X) r i*entry B (takeJet ell Y) (q.val-r) j)*_ = _
  simp only [entry,at_,dif_pos hq,dif_pos sub,read_take,inputAt]

def params (w ell e q k:ℕ):Fin 5→ℕ:=![w,ell,e,q,k]
theorem uniform:
    ∃C h:ℕ,∀w ell e:ℕ,∀(B:Module.Basis (Fin e) TruncatedProbeMenu.Base A)
      (q:Fin ell) (k:Fin e) (N:ℕ),w≤N → ell≤N → e≤N →
      ∀x y:Jet (NativeWords.Word A w) ell,∃t,t≤C*(N+1)^h ∧
        let F:=PermissionCoordinatePrinter.executor
        let v:=params w ell e q k
        let xs:=data_ w ell e (entry B x) (entry B y) (constants B w)
        let R:=run F.machine (F.boot v (memory xs)) t
        let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (5+F.recordPrinter.scratch)).slot 3) z 0
        xs.length=w*(2*(ell*e)+e*e*e) ∧
        view out (answer w ell e q) w=encode w (coord B w (readJet ell q (x*y)) k) ∧
        F.machine.table[code (read R)]=none:=by
  obtain ⟨C,h,run_⟩:=PermissionCoordinateMachine.uniform
  refine ⟨C,h,?_⟩;intro w ell e B q k N hw hl he x y
  let v:=params w ell e q k
  have bound:∀j,v j≤N:=by intro j;fin_cases j <;> first | exact hw | exact hl | exact he | exact q.isLt.le.trans hl | exact k.isLt.le.trans he
  obtain ⟨t,ht,bytes,_,correct,halt⟩:=run_ v N bound q.isLt k.isLt (entry B x) (entry B y) (constants B w)
  refine ⟨t,ht,bytes,?_,halt⟩
  exact correct.trans (congrArg (encode w) (quotient B x y q k))

#print axioms quotient
#print axioms uniform
end Paper7.PermissionCoordinateJet
