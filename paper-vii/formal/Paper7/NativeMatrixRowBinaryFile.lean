import Paper7.NativeMatrixRowMachine
import Paper7.NativeOriginalCoordinateFile

/-! One ordinary binary transducer computes every coordinate of the
entire original matrix row form, with its actual source geometry and
all original column bits. -/
namespace Paper7.NativeMatrixRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial BigOperators

theorem map_form {R S:Type} [CommRing R] [CommRing S] (φ:R≃+*S)
    {a B:ℕ} (G:Layout a B) (T:Word (a+1)) (z:R) (p:Fin B) (i:Fin (G.rows p))
    (bits:Fin (G.cols p)→Bool):
    φ (form G (weights G T z) p bits i)=form G (weights G T (φ z)) p bits i:=by
  simp only [form,map_sum,apply_ite,map_zero,weights,NativeWordJet.map_probe]

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n a B:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (G:Layout a B) (T:Word (a+1)) (p:Fin B) (i:Fin (G.rows p))
        (bits:Fin (G.cols p)→Bool) (z:NativeWords.Word (NativeOrder.Coeff f ell) w),
        let N:=G.cols p
        let xs:=sourceFile a (G.rowSlot p i).val (fun j=>(G.colSlot p j).val) bits
          (PermissionJetInverseSource.file ell (originalArray f hm degree z)
            (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
        let source:=RawFamily.binarySource (by decide : 7≤252) ![w,ell,n,a,2^a,T.val,N] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (h:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (accumulator w ell n a N) (n+1) q h) w=
            encode w (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
              ((finCongr degree).symm h,q) (form G (weights G T z) p bits i)):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n a B f hm degree G T p i bits z
  dsimp only
  intro q h
  let xs:=sourceFile a (G.rowSlot p i).val (fun j=>(G.colSlot p j).val) bits
    (PermissionJetInverseSource.file ell (originalArray f hm degree z)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
  have file_:=values ![w,ell,n,a,2^a,T.val,G.cols p] xs
    (slot w (accumulator w ell n a (G.cols p)) (n+1) q h) w
  have original:=source_output f hm degree G T p i id bits (equiv (AdjoinRoot f) w ell z)
  dsimp only at original
  rw [original_array] at original
  change rep f hm degree _ _ (form G (weights G T (equiv (AdjoinRoot f) w ell z)) p bits i) at original
  rw [←map_form (equiv (AdjoinRoot f) w ell)] at original
  have coordinates:=(original q h q.isLt h.isLt).trans
    (congrArg (encode w) (component f hm degree _ q h))
  rw [original_coordinate] at coordinates
  exact file_.trans coordinates

#print axioms binary_file
end Paper7.NativeMatrixRow
