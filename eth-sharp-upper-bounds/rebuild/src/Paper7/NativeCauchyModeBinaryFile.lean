import Paper7.NativeCauchyBinaryFile
import Paper7.NativeCauchyMode

/-! Every coordinate of the original public mode coefficient is
returned by one ordinary standard binary transducer. The bounded
public stride and mode exponent are charged numerical parameters. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  PermissionCoordinateJet CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

def modeAllT (w ell n L center t excluded stride count:Term k):Family k:=
  let e:=n.plus (.constant 1)
  .seq (NativeJetBinaryPower.prepareT w ell n (.constant 0))
    (modeCode w ell e L center t excluded stride count (.constant 0)
      (NativeJetBinaryPower.tableT w ell e (.constant 0))
      (NativeJetBinaryPower.zeroT w ell e (.constant 0)))
@[irreducible] def modeFamily:Family 9:=modeAllT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

theorem mode_source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell p:ℕ} (C T O:Word p) (different:T≠O) (stride count:ℕ) (z:AlgebraWord f w ell):
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
    rep f hm degree (rows 0 (NativeBinary.memory xs) (modeFamily.rows ![w,ell,n,2^p,C.val,T.val,O.val,stride,count]))
      (resultBase w ell n) (mode C T O stride count z):=by
  let v:Fin 9→ℕ:=![w,ell,n,2^p,C.val,T.val,O.val,stride,count]
  let wt:Term 9:=.var 0;let lt:Term 9:=.var 1;let nt:Term 9:=.var 2
  let e:Term 9:=nt.plus (.constant 1)
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
  let mid:=rows 0 (NativeBinary.memory xs) (NativeJetBinaryPower.prepare w ell n 0)
  have ready:=NativeJetBinaryPower.prepared f hm degree z []
  have table_eval:(NativeJetBinaryPower.tableT wt lt e (.constant 0)).eval v=
      NativeJetBinaryPower.tableBase w ell (n+1) 0:=by
    simp only [NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  have zero_eval:(NativeJetBinaryPower.zeroT wt lt e (.constant 0)).eval v=
      NativeJetBinaryPower.zeroBase w ell (n+1) 0:=by
    simp only [NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,
      Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  have computed:=mode_value wt lt e (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.constant 0)
    (NativeJetBinaryPower.tableT wt lt e (.constant 0)) (NativeJetBinaryPower.zeroT wt lt e (.constant 0))
    v f hm degree rfl C T O different rfl rfl rfl rfl mid z
    (by
      rw [zero_eval]
      change 0+NativeJetStore.size w ell (n+1)≤NativeJetBinaryPower.zeroBase w ell (n+1) 0+1
      simp only [NativeJetStore.size,NativeJetBinaryPower.zeroBase,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size]
      omega)
    (by
      rw [table_eval,zero_eval]
      change NativeJetBinaryPower.tableBase w ell (n+1) 0+w*((n+1)*(n+1)*(n+1))≤
        NativeJetBinaryPower.zeroBase w ell (n+1) 0+1
      unfold NativeJetBinaryPower.zeroBase;omega)
    ready.2.1 (by rw [table_eval];exact ready.2.2.2)
  dsimp only at computed
  rw [zero_eval] at computed
  dsimp only;rw [modeFamily]
  simp only [modeAllT,Family.rows,NativeJetBinaryPower.prepare_rows,rows_append]
  exact computed.2

theorem mode_binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n p stride count:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (C T O:Word p) (_different:T≠O) (z:AlgebraWord f w ell),
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
        let source:=RawFamily.binarySource (by decide : 9≤252) ![w,ell,n,2^p,C.val,T.val,O.val,stride,count] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (resultBase w ell n) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (mode C T O stride count z)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files modeFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n p stride count f hm degree C T O different z
  dsimp only
  intro q i
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
  have file_:=values ![w,ell,n,2^p,C.val,T.val,O.val,stride,count] xs (slot w (resultBase w ell n) (n+1) q i) w
  exact file_.trans (((mode_source_output f hm degree C T O different stride count z) q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i)))

#print axioms mode_source_output
#print axioms mode_binary_file
end Paper7.NativeCauchyMachine
