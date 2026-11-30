import Paper7.NativeDfsFrozenLayout

noncomputable section
namespace Paper7.NativeDfsLeaf.FrozenInput
open FinitePrecision NativeBinary NativeFinite MainReconstruction Polynomial
open PermissionJetRingRegisters PermissionCoordinateInput PermissionCompanionPolynomial
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

theorem whole (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w:ℕ) {p ell:ℕ} (x:AlgebraWord f p ell):
    xBlock w ell (n+1) (fun i j=>((array f hm deg x i j).val:Word w))=
      xBlock w ell (n+1) (array f hm deg (canonical f hm deg w x)):=by
  apply List.flatMap_congr;intro i hi
  have hit:i<ell*(n+1):=List.mem_range.mp hi
  have a:i/(n+1)<ell:=(Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mpr hit
  have b:i%(n+1)<n+1:=Nat.mod_lt _ (Nat.zero_lt_succ _)
  exact congrArg (encode w) (coordinate f hm deg w x ⟨_,a⟩ ⟨_,b⟩).symm

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (n:ℕ) (deg:f.natDegree=n+1) (p w ell:ℕ) (x:AlgebraWord f p ell),
    p≤w→Fields.bits (F (RawFamily.binarySource (by decide:4≤252) (params p w ell (n+1)) (xBlock p ell (n+1) (array f hm deg x))))=
      xBlock w ell (n+1) (array f hm deg (canonical f hm deg w x)):=by
  obtain ⟨D,o,F,A,e,clk,real⟩:=physical (by decide:4≤252) .empty code_ budget capacity
  refine ⟨D,o,F,A,e,clk,?_⟩;intro f hm n deg p w ell x bounds
  let v:=params p w ell (n+1);let xs:=xBlock p ell (n+1) (array f hm deg x)
  have used:=real v xs (Nat.zero_lt_succ _)
  simp only [Family.rows,rows] at used
  exact used.trans ((printed p w ell (n+1) bounds (array f hm deg x)).trans (whole f hm deg w x))

end Paper7.NativeDfsLeaf.FrozenInput
#print axioms Paper7.NativeDfsLeaf.FrozenInput.ordinary
