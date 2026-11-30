import Paper7.NormalBarrierSamplingFile

/-! The rejection machine reads the actual coefficient bits of the
chosen extension. The finite sample space is exactly its fair-bit
tape, and the returned records encode the first nonzero field draws. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling
open NativeDfsControl NativeDfsControl.Files NativeValueOracle QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {K : Type} [Zero K] [DecidableEq K]

structure Encoding (K : Type) [Zero K] where
  e : ℕ
  chart : (Fin e→Bool)≃K
  zero : chart (fun _=>false)=0

def Encoding.code (C : Encoding K) (x : K) : Word := List.ofFn (C.chart.symm x)
def Encoding.word (C : Encoding K) (x : Option K) : Word := x.elim [] C.code

omit [DecidableEq K] in
theorem Encoding.width (C : Encoding K) (x : K) : (C.code x).length=C.e := List.length_ofFn

omit [DecidableEq K] in
theorem Encoding.nonzero (C : Encoding K) (x : K) : true∈C.code x ↔ x≠0 := by
  simp only [Encoding.code,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩ eq
    have z:C.chart.symm (0:K)=fun _=>false := by rw [←C.zero,C.chart.symm_apply_apply]
    rw [eq,z] at hi;contradiction
  · intro nz
    by_contra! h
    have zero:C.chart.symm x=fun _=>false := by
      funext i;exact Bool.eq_false_iff.mpr (h i)
    apply nz
    rw [←C.chart.apply_symm_apply x,zero,C.zero]

theorem Encoding.same_draw {r : ℕ} (C : Encoding K) (x : Fin r→K) :
    File.select (List.ofFn (fun i=>C.code (x i)))=C.word (first x) := by
  induction r with
  | zero=>simp [File.select,Encoding.word,first]
  | succ r ih=>
    rw [List.ofFn_succ,File.select]
    simp only [Encoding.nonzero,first]
    by_cases h:x 0=0
    · rw [if_neg (not_not.mpr h),if_pos h]
      exact ih (fun i=>x i.succ)
    · rw [if_pos h,if_neg h];rfl

def Encoding.row {r : ℕ} (C : Encoding K) (x : Fin r→K) : Word :=
  FoldFiles.frames (List.ofFn (fun i=>C.code (x i)))

theorem Encoding.scan {r : ℕ} (C : Encoding K) :
    Prints (C.row (r:=r)) (fun x=>C.word (first x)) :=
  (File.ordinary.reindex (fun x : Fin r→K=>List.ofFn (fun i=>C.code (x i)))).congr C.same_draw

def Encoding.tape {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r) : Word :=
  pair [] (FoldFiles.frames (List.ofFn (fun i=>C.row (x i))))

theorem Encoding.all_rows {w r : ℕ} (C : Encoding K) :
    Prints (C.tape (w:=w) (r:=r))
      (fun x=>FoldFiles.frames (List.ofFn (fun i=>C.word (first (x i))))) := by
  let rows:=fun x : Seed (K:=K) w r=>List.ofFn (fun i=>List.ofFn (fun j=>C.code (x i j)))
  have initial : (fun x=>pair [] (FoldFiles.frames ((rows x).map FoldFiles.frames)))=C.tape := by
    funext x;dsimp only [rows];rw [List.map_ofFn];rfl
  rw [←initial]
  apply (File.independent.reindex rows).congr
  intro x
  dsimp only [rows,Function.comp_def];rw [List.map_ofFn]
  apply congrArg FoldFiles.frames
  apply congrArg List.ofFn
  funext i;exact C.same_draw (x i)

omit [DecidableEq K] in
theorem Encoding.row_bytes {r : ℕ} (C : Encoding K) (x : Fin r→K) :
    (C.row x).length=r*(2*C.e+1) := by
  rw [Encoding.row,Addresses.frame_length]
  simp only [List.map_ofFn,Function.comp_def,Encoding.width,List.ofFn_const,List.sum_replicate,List.length_ofFn,smul_eq_mul]
  ring

omit [DecidableEq K] in
theorem Encoding.tape_bytes {w r : ℕ} (C : Encoding K) (x : Seed (K:=K) w r) :
    (C.tape x).length=w*(2*(r*(2*C.e+1))+1)+1 := by
  rw [Encoding.tape,NativeDfsLeaf.Product.pair_size,Addresses.frame_length]
  simp only [List.length_nil,List.map_ofFn,Function.comp_def,Encoding.row_bytes,List.ofFn_const,List.sum_replicate,
    List.length_ofFn,smul_eq_mul]
  ring

omit [DecidableEq K] in
theorem Encoding.entropy [Fintype K] (C : Encoding K) (w r : ℕ) :
    Fintype.card (Seed (K:=K) w r)=2^(w*r*C.e) := finite_bits w r C.e C.chart

end Paper7.NormalBarrier.Sampling
#print axioms Paper7.NormalBarrier.Sampling.Encoding.all_rows
#print axioms Paper7.NormalBarrier.Sampling.Encoding.tape_bytes
