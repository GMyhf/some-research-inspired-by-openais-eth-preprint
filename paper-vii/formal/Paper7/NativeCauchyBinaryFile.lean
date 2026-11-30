import Paper7.NativeCauchyProbe
import Paper7.NativeJetBinaryOutput

/-! A standard ordinary binary-file transducer computes every
coordinate of the entire original public Cauchy probe. Its only
payload is the original argument and original monic coefficients. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  PermissionCoordinateJet CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

def allT (w ell n L center t excluded:Term k):Family k:=
  let e:=n.plus (.constant 1)
  .seq (NativeJetBinaryPower.prepareT w ell n (.constant 0))
    (probeCode w ell e L center t excluded (.constant 0)
      (NativeJetBinaryPower.tableT w ell e (.constant 0))
      (NativeJetBinaryPower.zeroT w ell e (.constant 0)))

@[irreducible] def machineFamily:Family 7:=allT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def resultBase (w ell n:ℕ):ℕ:=NativeJetBinaryPower.zeroBase w ell (n+1) 0+2*NativeJetStore.size w ell (n+1)+1

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell p:ℕ} (C T O:Word p) (z:AlgebraWord f w ell):
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
    rep f hm degree (rows 0 (NativeBinary.memory xs) (machineFamily.rows ![w,ell,n,2^p,C.val,T.val,O.val]))
      (resultBase w ell n) (probe _ C T O z):=by
  let v:Fin 7→ℕ:=![w,ell,n,2^p,C.val,T.val,O.val]
  let wt:Term 7:=.var 0;let lt:Term 7:=.var 1;let nt:Term 7:=.var 2
  let e:Term 7:=nt.plus (.constant 1)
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
  have computed:=probe_value wt lt e (.var 3) (.var 4) (.var 5) (.var 6) (.constant 0)
    (NativeJetBinaryPower.tableT wt lt e (.constant 0)) (NativeJetBinaryPower.zeroT wt lt e (.constant 0))
    v f hm degree rfl C T O rfl rfl rfl rfl mid z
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
  dsimp only;rw [machineFamily]
  simp only [allT,Family.rows,NativeJetBinaryPower.prepare_rows,rows_append]
  exact computed.2

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n p:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (C T O:Word p) (z:AlgebraWord f w ell),
        let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
        let source:=RawFamily.binarySource (by decide : 7≤252) ![w,ell,n,2^p,C.val,T.val,O.val] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (resultBase w ell n) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (probe _ C T O z)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n p f hm degree C T O z
  dsimp only
  intro q i
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) []
  have file_:=values ![w,ell,n,2^p,C.val,T.val,O.val] xs (slot w (resultBase w ell n) (n+1) q i) w
  exact file_.trans (((source_output f hm degree C T O z) q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i)))

#print axioms source_output
#print axioms binary_file
end Paper7.NativeCauchyMachine
