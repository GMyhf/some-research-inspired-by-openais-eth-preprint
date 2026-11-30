import Paper7.NativeUniversalLegalityLiteral
import Paper7.NativeScheduleMembershipWitness
import Paper7.NativeScheduleMembershipGuard

/-! A single explicit, freely supplied, valid Boolean DAG is the source of
each complete problem. The appended records execute in their respective
arithmetic/Boolean runtimes. The upper and many-one lower bounds agree on
exactly these same caller bytes. -/
noncomputable section
namespace Paper7.NativeRecognition.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeBoolean
open NativeDfsControl NativeDfsControl.Files NativeScheduleMembership
attribute [local irreducible] Prints
set_option maxHeartbeats 800000

structure Given where
  n : ℕ
  ops : List Op
  valid : Valid (Evaluation.base n) ops
def Given.desc (g : Given) := Evaluation.oneBit g.n g.ops
def Given.file (g : Given) := Files.pair (CircuitFile g.desc) [false,true]
def width (g : Given) := 7*g.desc.write.length+1
def carrier (g : Given) := 1*((g.file.length+1)^1)

theorem width_fit (g : Given) : width g≤carrier g := by
  have size : (CircuitFile g.desc).length=g.desc.write.length*7 :=
    List.length_ofFn
  simp only [width,carrier,Given.file,Files.pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.length_append,pow_one,one_mul,size,
    List.length_cons,List.length_nil];omega

abbrev InputWitness := Witness Given.file 1 1
def cut (v : InputWitness) (i : Fin (width v.1)) := v.2 (Fin.castLE (width_fit _) i)
def source := @witnessFile Given Given.file 1 1

theorem cut_file (v : InputWitness) : List.ofFn (cut v)=(List.ofFn v.2).take (width v.1) := by
  apply List.ext_getElem
  · have h := width_fit v.1
    simp only [List.length_ofFn,List.length_take];change width v.1=min (width v.1) (carrier v.1)
    omega
  · intro i h h';rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn];rfl

theorem paired : Prints source (fun v=>Fields.bits (ReductionLanguages.pair (BinaryCode.query v.1.desc) (cut v))) := by
  let old := fun v : InputWitness=>v.1.file
  let body := fun v : InputWitness=>CircuitFile v.1.desc
  let line := fun v : InputWitness=>List.ofFn v.2
  have get : Prints source body := (fst_ old line).first
  have watch : Prints source (fun v=>tally (width v.1)) :=
    get.length_.successor.congr (fun v=>by
      congr 1
      simp only [body,CircuitFile,Fields.bits,List.length_ofFn,width]
      change v.1.desc.write.length*7+1=7*v.1.desc.write.length+1;omega)
  have pref := (Physical.measured_prefix watch (snd_ old line) (fun v=>by
    simp only [tally,List.length_replicate,line,List.length_ofFn];exact width_fit v.1)).1
  have chosen : Prints source (fun v=>List.ofFn (cut v)) :=
    pref.congr (fun v=>by rw [cut_file];simp only [tally,List.length_replicate,line])
  exact (get.both chosen).congr (fun v=>(ShortWitness.original_pair ..).symm)

theorem unsat_upper : Upper Given.file (unsat ∘ Given.desc) := by
  classical
  obtain ⟨V,validates⟩ := StandardCount.verifier
  let input := fun v : InputWitness=>ReductionLanguages.pair (BinaryCode.query v.1.desc) (cut v)
  let chk := verdict V ∘ input
  apply certificates 1 1 chk (paired.then_ ((print_accepts V).reindex input))
  intro g
  have read (y : Fin (carrier g)→Bool) : chk ⟨g,y⟩=true ↔
      BinaryCode.tailZero g.n (cut ⟨g,y⟩) ∧
      CountCompiler.BooleanDAG.eval g.n g.ops
        (BinaryCode.restricted (StandardCount.witness_fits g.desc) (cut ⟨g,y⟩))=true := by
    simp only [chk,Function.comp_apply,input,verdict,decide_eq_true_eq]
    exact (validates g.n g.ops g.valid (cut ⟨g,y⟩)).trans (and_congr_right (fun _=>CountCompiler.BooleanDAG.semantic ..))
  constructor
  · intro fail
    obtain ⟨x,nonzero⟩ : ∃x,CountCompiler.BooleanDAG.eval g.n g.ops x=true := by
      simpa only [Function.comp_apply,unsat,Given.desc,Evaluation.oneBit,not_forall,Bool.not_eq_false] using fail
    let w := BinaryCode.padded g.n (width g) x
    let y := BinaryCode.padded (width g) (carrier g) w
    have back : cut ⟨g,y⟩=w := BinaryCode.restricted_padded (width_fit g) w
    refine ⟨y,(read y).mpr ?_⟩
    rw [back]
    exact ⟨BinaryCode.padded_tail (StandardCount.witness_fits g.desc) x,
      (BinaryCode.restricted_padded (StandardCount.witness_fits g.desc) x) ▸ nonzero⟩
  · rintro ⟨y,seen⟩ empty
    have h := (read y).mp seen
    have no := empty (BinaryCode.restricted (StandardCount.witness_fits g.desc) (cut ⟨g,y⟩))
    exact Bool.noConfusion (no.symm.trans h.2)

theorem unsat_lower : Hard Given.file (unsat ∘ Given.desc) := by
  classical
  rintro L ⟨V,c,d,sat⟩
  let C := CountCompiler.circuit V c d
  let make := fun x : Input=>(⟨(C x).inputs,(C x).body,(CountCompiler.exact V c d x).2.2.2.1⟩ : Given)
  have same (x : Input) : (make x).desc=C x := by
    have ext (E : Description) (h : E.precision=1) : Evaluation.oneBit E.inputs E.body=E := by
      cases E with | mk n p ops=>cases h;rfl
    exact ext (C x) (CountCompiler.exact V c d x).2.1
  obtain ⟨M,o,A,e,clock,_⟩ := CountCompiler.physical V c d
  have first : Prints Fields.bits (CircuitFile ∘ C) := by
    unfold Prints
    exact ⟨M,o,_,A,e,clock,fun x=>by simp only [Function.comp_apply,CircuitFile,Fields.word_bits,C]⟩
  refine ⟨make,(first.both (constant Fields.bits [false,true])).congr (fun x=>by simp [Given.file,same]),?_⟩
  intro x
  have wh := (CountCompiler.exact V c d x).2.2.2.2.1
  change L x ↔ unsat (make x).desc
  rw [same]
  constructor
  · intro yes y
    cases h : CountCompiler.BooleanDAG.eval (C x).inputs (C x).body y with
    | false=>rfl
    | true=>exact False.elim ((sat x).mpr ⟨y,(wh y).mp h⟩ yes)
  · intro zero
    by_contra notL
    obtain ⟨y,hy⟩ := (sat x).mp notL
    exact Bool.noConfusion ((zero y).symm.trans ((wh y).mpr hy))

def complete {α : Type} (file : α→Files.Word) (p : α→Prop) := Upper file p ∧ Hard file p
theorem transfer (p : Given→Prop) (e : ∀g,p g ↔ unsat g.desc) : complete Given.file p := by
  obtain ⟨L,co,cert⟩ := unsat_upper
  refine ⟨⟨L,co,fun g=>(cert g).trans (e g).symm⟩,?_⟩
  intro U h
  obtain ⟨f,compiler,exact_⟩ := unsat_lower U h
  exact ⟨f,compiler,fun x=>(exact_ x).trans (e _).symm⟩

theorem full_box : complete (fun g : Given=>(checkHalf g.desc).file) (fun g=>(checkHalf g.desc).good) :=
  transfer _ (fun g=>legal_exactly g.desc)

theorem schedule (L : List ℕ) (c : ℕ) :
    complete (fun g : Given=>(guarded g.desc).file) (fun g=>(guarded g.desc).member_ L c) :=
  transfer _ (fun g=>exact_guard g.desc L c)

end Paper7.NativeRecognition.Original
