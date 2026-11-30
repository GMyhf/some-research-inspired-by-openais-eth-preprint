import Paper7.AlgebraPermissionCompanionCombined

/-! End-to-end actual finite free jet multiplication from a monic
defining polynomial and its two original operands. The entire structure
table is generated and populated by this same fixed physical machine. -/
namespace Paper7.PermissionCompanionPhysical
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision NativeFinite
  PermissionCompanionSource PermissionCompanionCombined PermissionCoordinateAlgebra PermissionCoordinateMachine
  PermissionCoordinateJet MainReconstruction Polynomial
open scoped BigOperators Polynomial
variable {A:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] {n:ℕ}
  (B:Module.Basis (Fin (n+1)) TruncatedProbeMenu.Base A) (a:A) (f:Fin (n+1)→TruncatedProbeMenu.Base)
  (rows_:∀i,B i=a^i.val) (relation:aeval a (PermissionCompanion.modulus f)=0)

include rows_ relation in
theorem constants (w:ℕ) (i j k:Fin (n+1)):
    matrix (TruncatedProbeMenu.reduce w∘f) i j k=PermissionCoordinateAlgebra.constants B w i j k:=by
  simp only [matrix,dif_pos k.isLt,PermissionCoordinateAlgebra.constants,index]
  rw [←PermissionCompanion.maps,PermissionCompanion.constants f a B rows_ relation]

include rows_ relation in
theorem value_ {w ell:ℕ} (x y:Jet (NativeWords.Word A w) ell) (q:Fin ell) (k:Fin (n+1)):
    value (n+1) q k (entry B x) (entry B y) (matrix (TruncatedProbeMenu.reduce w∘f))=
    coord B w (readJet ell q (x*y)) k:=by
  rw [←PermissionCoordinateJet.quotient B x y]
  unfold value
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  rw [constants B a f rows_ relation w ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩ k]

theorem original:
    ∃C h:ℕ,∀w ell n:ℕ,∀(B:Module.Basis (Fin (n+1)) TruncatedProbeMenu.Base A) (a:A)
      (f:Fin (n+1)→TruncatedProbeMenu.Base), (∀i,B i=a^i.val) → aeval a (PermissionCompanion.modulus f)=0 →
      ∀(q:Fin ell) (k:Fin (n+1)) (N:ℕ),w≤N → ell≤N → n+1≤N →
      ∀x y:Jet (NativeWords.Word A w) ell,∃t,t≤C*(N+1)^h ∧
        let F:=machineFamily
        let v:=params w ell n q k
        let xs:=file ell (entry B x) (entry B y) (TruncatedProbeMenu.reduce w∘f)
        let R:=run F.machine (F.boot v (memory xs)) t
        let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (5+F.recordPrinter.scratch)).slot 3) z 0
        xs.length=w*(2*(ell*(n+1))+(n+1)) ∧
        view out (answer w ell (n+1) q) w=encode w (coord B w (readJet ell q (x*y)) k) ∧
        F.machine.table[code (read R)]=none:=by
  let F:=machineFamily
  obtain ⟨C,h,hw⟩:=F.physical;refine ⟨C,h,?_⟩
  intro w ell n B a f hb hr q k N hw' hl he x y
  let v:=params w ell n q k
  let c:=TruncatedProbeMenu.reduce w∘f
  let xs:=file ell (entry B x) (entry B y) c
  have bound:∀j,v j≤N:=by
    intro j;fin_cases j <;> first | exact hw' | exact hl | exact (Nat.le_succ n).trans he | exact q.isLt.le.trans hl | exact k.isLt.le.trans he
  obtain ⟨t,ht,mem,halt⟩:=hw v N bound (memory xs)
  rw [show F.rows v=fullRows w ell n q k from PermissionCompanionCombined.actual v] at mem
  have val:=PermissionCompanionSource.evaluate ell q k q.isLt (entry B x) (entry B y) c
  have len:=(raw ell (entry B x) (entry B y) c).1
  refine ⟨t,ht,len,?_,halt⟩
  rw [funext mem];exact val.trans (congrArg (encode w) (value_ B a f hb hr x y q k))

#print axioms constants
#print axioms original
end Paper7.PermissionCompanionPhysical
