import Paper7.GlobalParityModulusVerifier
import Paper7.GlobalParitySelectedFour

/-! The selected-field verifier goes through the original parsimonious host
and the actual lowest permission bit, with arbitrary witness multiplicity. -/
namespace Paper7.GlobalParityModulusRequest
open GlobalParityModulusVerifier GlobalParityModulusSamples GlobalParityModulusSelection
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape NativeBinary PermissionFixedPhysicalMap
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

structure Job where
  x : Input
  n : ℕ
  v : Row (n+1)
  r : Raw (n+1)

def publicWord (a : Job) := RawTape.bits a.v ++ List.ofFn a.r.1 ++ List.ofFn a.r.2 ++ List.ofFn a.x.2

def source (a : Job) := NativeBoolean.ParameterStream.binarySource (by decide : 3≤123) (env a.n a.x.1) (publicWord a)

def public_ (a : Job) : GlobalParityPaddedRequest.Public witness :=
  ⟨env a.n a.x.1,publicWord a,by
    change a.n+1+(a.n+1)+(a.n+1)+a.x.1=(publicWord a).length
    simp [publicWord,RawTape.bits_length];omega⟩

theorem slice {d : ℕ} (pre post : List Bool) (f : Fin d→Bool) :
    ResidueSlices.rawBits (memory (pre++List.ofFn f++post)) pre.length d=f := by
  have h := PermissionExposedInputFile.at_slice pre (List.ofFn f) post
  rw [List.length_ofFn] at h
  exact funext (view_field _ _ _ f h)

theorem file_joined (V : Verifier) (a : Job) (u : Fin a.n→Bool) :
    rows 0 (memory (publicWord a++List.ofFn u)) ((program V).rows (env a.n a.x.1)) (output.eval (env a.n a.x.1)) =
      (bit (filterBit a.v a.r (List.ofFn u)) && Witness.verify V a.x u) := by
  let A := RawTape.bits a.v; let B := List.ofFn a.r.1; let C := List.ofFn a.r.2; let D := List.ofFn a.x.2
  let ws := List.ofFn u; let m:=memory (publicWord a++ws)
  have la : A.length=a.n+1 := RawTape.bits_length _
  have lb : B.length=a.n+1 := List.length_ofFn
  have lc : C.length=a.n+1 := List.length_ofFn
  have ld : D.length=a.x.1 := List.length_ofFn
  have take_ {h : ℕ} (pre post : List Bool) (f : Fin h→Bool)
      (eq : publicWord a++ws=pre++List.ofFn f++post) : ResidueSlices.rawBits m pre.length h=f := by
    change ResidueSlices.rawBits (memory (publicWord a++ws)) _ _=_; rw [eq]; exact slice ..
  have exact0 := take_ [] (B++C++D++ws) (fun i=>bit (entry a.v i)) (by simp [publicWord,RawTape.bits,B,C,D,List.append_assoc])
  have exact1 := take_ A (C++D++ws) a.r.1 (by simp [publicWord,A,C,D,List.append_assoc])
  have exact2 := take_ (A++B) (D++ws) a.r.2 (by simp [publicWord,A,B,D,List.append_assoc])
  have exact3 := take_ (A++B++C) ws a.x.2 (by rfl)
  have exact4 := take_ (A++B++C++D) [] u (by simp [ws,publicWord,A,B,C,D])
  simp only [List.length_append,la,lb,lc,ld,List.length_nil] at exact0 exact1 exact2 exact3 exact4
  have bits (b : Fin (a.n+1)→Bool) (i : Fin (a.n+1)) : b i=bit (entry (coeffRow b) i) := by
    rw [coeffRow,entry_packed]; exact (GlobalParityRawSamples.bitEquiv.apply_symm_apply (b i)).symm
  exact joined V a.x a.n a.v a.r u m (fun i => congrFun exact0 i)
    (fun i => (congrFun exact1 i).trans (bits _ _)) (fun i => (congrFun exact2 i).trans (bits _ _)) exact3 exact4

noncomputable def verdictCount (V : Verifier) (a : Job) :=
  Nat.card {u : Fin a.n→Bool // (bit (filterBit a.v a.r (List.ofFn u)) && Witness.verify V a.x u)=true}

theorem counted (V : Verifier) (a : Job) : (verdictCount V a : ZMod 2) = parity a.v (GlobalParityOrdinary.S V a.x a.n) a.r := by
  let p:=Witness.verify V a.x (m:=a.n); let e:=FiniteThreshold.wordEquiv a.n
  let S:=GlobalParityActualSamples.support p
  let f:=fun j : Fin (2^a.n) => functional a.v a.r.2 (decode a.v (coeffRow a.r.1)^j.val)
  let T:=S.filter (fun j=>f j=1)
  have eq : {u : Fin a.n→Bool // (bit (filterBit a.v a.r (List.ofFn u)) && p u)=true} ≃ {j // j∈T} := by
    apply Equiv.subtypeEquiv e; intro u
    have idx : (e u).val=FiniteThreshold.number u := rfl
    simp only [T,S,Finset.mem_filter,GlobalParityActualSamples.support,Finset.mem_univ,true_and,
      show (FiniteThreshold.wordEquiv a.n).symm (e u)=u from e.symm_apply_apply u,
      Bool.and_eq_true_iff,bit,decide_eq_true_eq,filter_exact,f,idx,GlobalParityRawSamples.spelling]
    exact and_comm
  have card : verdictCount V a=T.card := (Nat.card_congr eq).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])
  exact congrArg (fun z : ℕ => (z : ZMod 2)) card

theorem requested (V : Verifier) : ∃q : Job→Input, Computed source q ∧
    ∀a,GlobalParityWholeRequest.Answers (q a) (parity a.v (GlobalParityOrdinary.S V a.x a.n) a.r).val := by
  obtain ⟨f,⟨D,o,C,e,run_⟩,record⟩ := GlobalParityPaddedRequest.requested (program V) (by decide) witness N output
  refine ⟨fun a => f (public_ a),⟨D,o,C,e,fun a => run_ (public_ a)⟩,?_⟩; intro a
  have eq : Nat.card {u : Fin a.n→Bool // rows 0 (memory (publicWord a++List.ofFn u)) ((program V).rows (env a.n a.x.1)) (output.eval (env a.n a.x.1))=true}=verdictCount V a := by
    apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro u; rw [file_joined]
  obtain ⟨n,F,sm,th,hWire,answer⟩ := record (public_ a)
  refine ⟨n,F,sm,th,hWire,?_⟩; intro pol depth p H dt
  have low := answer pol depth p H dt
  change _=_ % 2 at low
  have cast := congrArg ZMod.val (counted V a)
  rw [ZMod.val_natCast] at cast
  exact low.trans ((congrArg (·%2) eq).trans (cast.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm))

#print axioms requested
end Paper7.GlobalParityModulusRequest
