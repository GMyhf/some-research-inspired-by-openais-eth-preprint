import Paper7.NativeUniversalLegalityCertificates
import Paper7.NativeDfsComparedFields
import Paper7.CircuitLanguageDecisionOutput

/-! Run the supplied ordinary Boolean DAG on its actual supplied input.
Convert the canonical #SAT verifier to a single-output machine by filling
its mandatory padding with actual zero cells and reading its accept bit. -/
noncomputable section
namespace Paper7.NativeRecognition
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeBoolean
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape
attribute [local irreducible] Prints

def verdict (V : Verifier) (x : Input) : Bool := @decide (Accepts V.decider x) (Classical.propDecidable _)

theorem print_accepts (V : Verifier) :
    Prints Fields.bits (fun x=>[verdict V x]) := by
  classical
  let D := V.decider
  let flag := fun x : Input=>decide (Accepts D x)
  unfold Prints
  refine ⟨DecisionOutput.device D,DecisionOutput.destination D,fun x=>Fields.word [flag x],V.coefficient+3,V.degree,?_,?_⟩
  · intro x
    obtain ⟨t,ht,halt,ans⟩ := accepts_clock D _ V.halts x
    obtain ⟨u,hu,st,head,out⟩ := DecisionOutput.printed D x t halt
    have same : (run D.machine (D.initial x) t).register D.accept=flag x := by
      apply Bool.eq_iff_iff.mpr
      simpa only [flag,decide_eq_true_eq] using ans
    rw [same] at out
    refine ⟨u,?_,st,head,out⟩
    have p : 1≤(x.1+1)^V.degree := Nat.one_le_pow _ _ (by omega)
    change t≤V.coefficient*(x.1+1)^V.degree at ht
    change u≤(V.coefficient+3)*(x.1+1)^V.degree
    rw [Nat.add_mul];omega
  · intro x;simp only [Fields.word_bits];rfl

structure BoolJob where
  inputs : ℕ
  ops : List Op
  legal : Valid (Evaluation.base inputs) ops
  assignment : Fin inputs→Bool

def BoolJob.desc (a : BoolJob) := NativeBoolean.Evaluation.oneBit a.inputs a.ops
def BoolJob.data (a : BoolJob) := List.ofFn a.assignment
def BoolJob.source (a : BoolJob) := Files.pair (CircuitFile a.desc) a.data
def BoolJob.width (a : BoolJob) := 7*a.desc.write.length+1
def BoolJob.witness (a : BoolJob) := BinaryCode.padded a.inputs a.width a.assignment
def BoolJob.result (a : BoolJob) := CountCompiler.BooleanDAG.eval a.inputs a.ops a.assignment

theorem zero_sub (x : List Bool) : x.flatMap (fun _=>[false])=List.replicate x.length false := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>simp [List.replicate_succ,ih]

theorem padded_list (a : BoolJob) : List.ofFn a.witness=a.data++List.replicate (a.width-a.inputs) false := by
  have fit := StandardCount.witness_fits a.desc
  change a.inputs≤a.width at fit
  apply List.ext_getElem
  · simp only [BoolJob.data,List.length_ofFn,List.length_append,List.length_replicate];omega
  · intro i hl hr
    rw [List.getElem_ofFn]
    by_cases h : i<a.inputs
    · simp [BoolJob.witness,BinaryCode.padded,h,BoolJob.data]
    · have beyond : a.data.length ≤ i := by simpa [BoolJob.data] using Nat.le_of_not_gt h
      simp [BoolJob.witness,BinaryCode.padded,h,List.getElem_append_right beyond]

theorem evaluated_file : Prints BoolJob.source (fun a=>[a.result]) := by
  classical
  let src := BoolJob.source
  let dag := fun a : BoolJob=>CircuitFile a.desc
  let bits := BoolJob.data
  have getD : Prints src dag := fst_ dag bits
  have getX : Prints src bits := snd_ dag bits
  have w : Prints src (fun a=>tally a.width) := getD.length_.successor.congr (fun a=>by
    congr 1
    simp only [dag,CircuitFile,Fields.bits,List.length_ofFn,BoolJob.width]
    change a.desc.write.length*7+1=7*a.desc.write.length+1;omega)
  have n : Prints src (fun a=>tally a.inputs) :=
    getX.length_.congr (fun a=>by simp [bits,BoolJob.data])
  have gap : Prints src (fun a=>tally (a.width-a.inputs)) :=
    ((w.both n).then_ (difference _ _)).congr (fun a=>by simp [tally])
  have zeros : Prints src (fun a=>List.replicate (a.width-a.inputs) false) :=
    (gap.then_ (substitute _ (fun _=>[false]))).congr (fun a=>by rw [zero_sub];simp [tally])
  have padded : Prints src (fun a=>List.ofFn a.witness) :=
    (getX.append zeros).congr (fun a=>(padded_list a).symm)
  have paired : Prints src (fun a=>Fields.bits (ReductionLanguages.pair (BinaryCode.query a.desc) a.witness)) :=
    (getD.both padded).congr (fun a=>(ShortWitness.original_pair ..).symm)
  obtain ⟨V,correct⟩ := StandardCount.verifier
  let word := fun a : BoolJob=>ReductionLanguages.pair (BinaryCode.query a.desc) a.witness
  apply (paired.then_ ((print_accepts V).reindex word)).congr
  intro a
  apply congrArg (fun b : Bool=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,word,verdict,BoolJob.desc,BoolJob.result]
  rw [correct _ _ a.legal]
  have fit : a.inputs≤a.width := StandardCount.witness_fits a.desc
  have tail : BinaryCode.tailZero a.inputs a.witness := BinaryCode.padded_tail fit a.assignment
  have orig : BinaryCode.restricted fit a.witness=a.assignment := BinaryCode.restricted_padded fit a.assignment
  change (BinaryCode.tailZero a.inputs a.witness ∧ Evaluation.valueOne a.inputs a.ops (BinaryCode.restricted fit a.witness)=1) ↔ _
  rw [orig]
  exact (and_iff_right tail).trans (CountCompiler.BooleanDAG.semantic a.inputs a.ops a.assignment)

end Paper7.NativeRecognition
