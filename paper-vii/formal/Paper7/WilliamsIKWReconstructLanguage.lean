import Paper7.WilliamsIKWReconstructCount
import Paper7.WilliamsIKWReconstructAnchors
import Paper7.WilliamsIKWAdvice

/-! A single NE decision procedure recognises the bit of some dense table
consistent with the header. Nonuniformly hardwiring the finite obstruction
and its distinguishing examples yields an ordinary circuit for that bit. -/
noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open NativeDfsControl NativeDfsControl.Files MainUniform.SparseLogic
open WilliamsHierarchy CircuitLanguages CircuitEncoding ReductionLanguages WilliamsCertificate
def consistent (h:Header) (f:Extension.Table h.m):Prop:=∀i,f (h.anchor i)=h.label i
def eligible (h:Header) (f:Extension.Table h.m):Prop:=h.dense f ∧ consistent h f
def decision (r:Question):Prop:=∃f:Extension.Table r.h.m,eligible r.h f ∧ f r.x=true
def Guess.good (a:Guess):Prop:=eligible a.r.h a.function ∧ a.function a.r.x=true
theorem ordinary:∃V:ReductionLanguages.Verifier,∀a:Guess,
    Accepts V.decider (Fields.word a.file)↔a.good:=by
  have decision_:Test Guess.file Guess.good:=and_ (and_ Guess.density_file Guess.anchor_rows) Guess.query_bit
  obtain ⟨V,law⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize decision_)
  exact ⟨V,fun a=>(law a).trans yes⟩
def realize (r:Question) (f:Extension.Table r.h.m):Guess:=
  ⟨r,fun i=>if h:i.val<2^r.h.m then f (Residues.cubeEnum _ ⟨i.val,h⟩) else false⟩
theorem realizes (r:Question) (f:Extension.Table r.h.m):(realize r f).function=f:=by
  funext u
  let i:=(Residues.cubeEnum _).symm u
  have inside:i.val<2^r.h.m:=i.isLt
  change (if h:i.val<2^r.h.m then f (Residues.cubeEnum _ ⟨i.val,h⟩) else false)=f u
  rw [dif_pos inside];exact congrArg f ((Residues.cubeEnum _).apply_symm_apply u)
theorem physical:∃L:Language,NE L ∧ ∀r:Question,L (Fields.word r.file)↔decision r:=by
  obtain ⟨V,law⟩:=ordinary;refine ⟨Universal.U V,Universal.universal_ne V,?_⟩
  intro r
  change (∃w:Fin r.capacity→Bool,Accepts V.decider (Fields.word (disk
    (Fields.bits (Fields.word r.file)) (List.ofFn w))))↔decision r
  rw [Fields.bits_word];constructor
  · rintro ⟨w,h⟩;let a:Guess:=⟨r,w⟩;exact ⟨a.function,(law a).mp h⟩
  · rintro ⟨f,good,at_⟩;refine ⟨(realize r f).w,(law (realize r f)).mpr ?_⟩
    change eligible r.h (realize r f).function ∧ (realize r f).function r.x=true
    rw [realizes];exact ⟨good,at_⟩
def fixed (r:Header):Word:=Files.pair r.body []
theorem raw (h:Header) (u:Fin h.m→Bool):fixed h++List.ofFn u=(⟨h,u⟩:Question).file:=by
  simp [fixed,Question.file,Files.pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem classifier (collapse:smallCircuits):∃A d:ℕ,∀h:Header,∃C:Circuit (Fin h.m),
    C.gates≤(fixed h).length+A*((fixed h).length+h.m+1)^d ∧
    ∀u:Fin h.m→Bool,C.eval u=true↔decision ⟨h,u⟩:=by
  obtain ⟨L,ne,go⟩:=physical;obtain ⟨A,d,small⟩:=collapse L (WilliamsHierarchy.ne_nexp L ne)
  refine ⟨A,d,?_⟩;intro h;let H:=fixed h;obtain ⟨B,size,ok⟩:=small (H.length+h.m)
  let C:=CircuitWilliams.restrictInstance H.get B;have ex:=CircuitWilliams.restricted H.get B
  refine ⟨C,ex.1.le.trans (Nat.add_le_add_left size _),?_⟩;intro u
  have fin:Fields.word (⟨h,u⟩:Question).file=⟨H.length+h.m,Fin.append H.get u⟩:=
    (congrArg Fields.word (raw h u).symm).trans (Universal.fixed_word H u)
  change (CircuitWilliams.restrictInstance H.get B).eval u=true↔_
  rw [ex.2,ok,←fin];exact go _
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.physical
#print axioms Paper7.WilliamsIKW.Reconstruction.classifier
