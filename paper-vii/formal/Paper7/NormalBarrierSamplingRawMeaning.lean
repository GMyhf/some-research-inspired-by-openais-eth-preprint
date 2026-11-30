import Paper7.NormalBarrierSamplingRaw
import Paper7.NormalBarrierSamplingConditional
import Paper7.NormalBarrierRejectionExpectation

/-! The raw coin file is a bijective encoding of the actual field draw
array. Thus the same physical sampler, including all its framing,
has the exact fair-tape probabilities already proved for rejection. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling
open NativeDfsControl NativeDfsControl.Files
open scoped Classical
variable {K : Type} [Zero K] [DecidableEq K]

def Encoding.rawEquiv (C : Encoding K) (w r : ℕ) : Seed (K:=K) w r ≃ (Fin (w*r*C.e)→Bool) where
  toFun x k :=
    let a:=finProdFinEquiv.symm k
    let b:=finProdFinEquiv.symm a.1
    C.chart.symm (x b.1 b.2) a.2
  invFun x i j := C.chart (fun k=>x (finProdFinEquiv (finProdFinEquiv (i,j),k)))
  left_inv x := by
    funext i j
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv x := by
    funext k
    obtain ⟨⟨ij,k⟩,rfl⟩:=(finProdFinEquiv (m:=w*r) (n:=C.e)).surjective k
    obtain ⟨⟨i,j⟩,rfl⟩:=(finProdFinEquiv (m:=w) (n:=r)).surjective ij
    simp only [Equiv.symm_apply_apply]

def Encoding.raw {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r) : Raw.Input :=
  ⟨w,r,C.e,C.rawEquiv w r x⟩

omit [DecidableEq K] in
theorem Encoding.raw_draw {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r)
    (i : Fin w) (j : Fin r) (k : Fin C.e) : (C.raw x).draw i j k=C.chart.symm (x i j) k := by
  simp only [Encoding.raw,Raw.Input.draw,Encoding.rawEquiv,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

omit [DecidableEq K] in
theorem Encoding.raw_tape {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r) :
    (C.raw x).tape=C.tape x := by
  unfold Raw.Input.tape Encoding.tape
  apply congrArg (pair [])
  apply congrArg QuotientRecovery.FoldFiles.frames
  apply congrArg List.ofFn
  funext i
  unfold Raw.Input.row Encoding.row
  apply congrArg QuotientRecovery.FoldFiles.frames
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext k
  exact C.raw_draw x i j k

omit [DecidableEq K] in
theorem Encoding.raw_prepared {w r : ℕ} (C : Encoding K) :
    Prints (fun x : Seed (K:=K) w r=>(C.raw x).source) C.tape :=
  (Raw.prepared.reindex C.raw).congr C.raw_tape

theorem Encoding.raw_sampled {w r : ℕ} (C : Encoding K) :
    Prints (fun x : Seed (K:=K) w r=>(C.raw x).source)
      (fun x=>QuotientRecovery.FoldFiles.frames (List.ofFn (fun i=>C.word (first (x i))))) :=
  C.raw_prepared.then_ C.all_rows

omit [DecidableEq K] in
theorem Encoding.raw_bits {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r) :
    (C.raw x).raw.length=w*r*C.e := Raw.entropy _

end Paper7.NormalBarrier.Sampling
#print axioms Paper7.NormalBarrier.Sampling.Encoding.rawEquiv
#print axioms Paper7.NormalBarrier.Sampling.Encoding.raw_sampled
