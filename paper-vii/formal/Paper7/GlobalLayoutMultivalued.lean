import Paper7.GlobalLayoutSignedMedia
import Paper7.GlobalLayoutNamedChart
import Paper7.NativeValueCommonDispatch

/-! The uniform one-call equivalence for the same physical Hamiltonian
permission source and a single public tagged format. The general chart
allows every separated point set, named layout, and permitted positive
padding count. A compact chart has the deterministic native spelling. -/
noncomputable section
namespace Paper7.GlobalLayout.Multivalued
open CNFPorts SignedSource NativeOrder NativeNetwork NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Advice CircuitLanguages CircuitLanguages.Preparation ReductionLanguages TruncatedProbeMenu
open scoped Polynomial Classical
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

structure General (j:Job) where
  f:Base[X]
  hm:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  ir:Irreducible (f.map PermissionCoordinateUnramified.red)
  ell:ℕ
  hl:0<ell
  filler:ℕ
  p:ℕ
  z:Relation.Reply (Coeff f ell) (CNFTables.net (CNFPadded.form (SignedMedia.plain j) filler) (Coeff f ell)) p
  legal:Relation.Legal (numericOrder hm (by rw [deg];omega) ell) p z
  room:count_ j<2^(p+1)
abbrev G:=(j:Job)×General j
def fields_ (x:G):Words.Instance:=
  ⟨x.2.f,x.2.hm,x.2.n,x.2.deg,x.2.ir,x.2.ell,x.2.hl,_,x.2.p,x.2.z⟩
def layout (x:G):Files.Word:=NamedChart.file x.2.z.g (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
def general (x:G):Files.Word:=pair (layout x) (CompleteFile.file (fields_ x))
def expected (x:G):=SignedMedia.target x.1

theorem digitWord (a:Words.Instance) (n:ℕ) (valid:Relation.Legal (Words.D a) a.p a.z)
    (meaning:contraction a.N=(n:Coeff a.f a.ell)):
    (CompleteFile.problem a).output=List.ofFn (digits (a.p+1) n):=by
  rw [CompleteFile.original a valid n meaning,NativeBinary.encode_cast,NativeBinary.low_digits];rfl
theorem givenMeaning (x:G):contraction (fields_ x).N=(count_ x.1:Coeff x.2.f x.2.ell):=by
  let φ:=CNFPadded.form (SignedMedia.plain x.1) x.2.filler
  have countEq:Nat.card (OrdinaryPermissions.model φ.val.F)=count_ x.1:=
    (SignedMedia.countPad (SignedMedia.plain x.1) x.2.filler).trans (SignedMedia.originalCount x.1)
  exact (CNFContraction.counted φ _).trans (congrArg (fun z:ℕ=>(z:Coeff x.2.f x.2.ell)) countEq)
theorem readGeneral:Prints general expected:=by
  have certified:Prints general (fun x=>List.ofFn (digits (x.2.p+1) (count_ x.1))):=by
    apply ((copy general).second.then_ (CompleteFile.postprocess.reindex fields_)).congr
    intro x;exact digitWord (fields_ x) (count_ x.1) x.2.legal (givenMeaning x)
  exact certified.then_ (WordClass.Advice.canonical _ _ (fun _=>Nat.succ_pos _) (fun x=>x.2.room))

abbrev Record:=G⊕Job
def subject:Record→Job:=Sum.elim Sigma.fst id
def file:Record→Files.Word:=Common.marked general SignedMedia.answer
def raw (z:Record):Files.Word:=pair (SignedSource.source (subject z)) (file z)
def target (z:Record):=SignedMedia.target (subject z)
theorem decoder:Prints raw target:=by
  let l:=fun x:G=>pair (SignedSource.source x.1) (general x)
  let r:=SignedMedia.paired
  have rearrange:Prints raw (Common.marked l r):=by
    have separate:Prints raw (fun z=>pair [Common.tag z] (Sum.elim general SignedMedia.answer z)):=
      (copy raw).second.congr (by intro z;cases z <;>rfl)
    apply (separate.first.both ((copy raw).first.both separate.second)).congr
    intro x;cases x <;>rfl
  apply (rearrange.then_ (Common.files ((copy l).second.then_ readGeneral) SignedMedia.decoder)).congr
  intro x;cases x <;>rfl

def Solver:Prop:=∃choose:Job→Record,(∀j,subject (choose j)=j) ∧ Prints SignedSource.source (file∘choose)

theorem all_answers (choose:Job→Record) (valid:∀j,subject (choose j)=j):
    Prints (fun j=>pair (SignedSource.source j) (file (choose j))) SignedMedia.target:=by
  have h:Prints (fun j=>pair (SignedSource.source j) (file (choose j))) (raw∘choose):=
    (copy _).congr (fun j=>congrArg (fun u=>pair (SignedSource.source u) (file (choose j))) (valid j).symm)
  exact (h.then_ (decoder.reindex choose)).congr (fun j=>congrArg SignedMedia.target (valid j))

theorem iff_collapse:Solver ↔ CountsInFP:=by
  constructor
  · rintro ⟨choose,valid,solves⟩
    exact SignedSource.lower (((copy SignedSource.source).both solves).then_ (all_answers choose valid))
  · intro hyp;exact ⟨Sum.inr,fun _=>rfl,(constant SignedSource.source [true]).both (SignedMedia.solve hyp)⟩

theorem records {bits:Job→Files.Word} (cook:Prints SignedSource.source bits) (choose:Job→Record)
    (valid:∀j,subject (choose j)=j) (readout:Prints (fun j=>pair (SignedSource.source j) (bits j)) (file∘choose)):CountsInFP:=
  iff_collapse.mp ⟨choose,valid,((copy SignedSource.source).both cook).then_ readout⟩

theorem partial_records {A:Type} (request:A→Job) (data_:A→Files.Word)
    (post:Prints (fun a=>pair (SignedSource.source (request a)) (data_ a)) (SignedMedia.target∘request))
    (select:Job→A) (correct:∀j,request (select j)=j) (collect:Prints SignedSource.source (data_∘select)):CountsInFP:=by
  apply SignedSource.lower
  have req:Prints SignedSource.source (SignedSource.source∘request∘select):=
    (copy SignedSource.source).congr (fun j=>congrArg SignedSource.source (correct j).symm)
  apply ((req.both collect).then_ (post.reindex select)).congr
  intro j;exact congrArg SignedMedia.target (correct j)

theorem advice (choose:Job→Record) (valid:∀j,subject (choose j)=j) (solves:Advised SignedSource.source (file∘choose)):
    Advised SignedSource.source SignedMedia.target:=by
  obtain ⟨ad,sz,run⟩:=solves
  exact ⟨ad,sz,((copy _).first.both run).then_ (all_answers choose valid)⟩

end Paper7.GlobalLayout.Multivalued
#print axioms Paper7.GlobalLayout.Multivalued.all_answers
#print axioms Paper7.GlobalLayout.Multivalued.iff_collapse
#print axioms Paper7.GlobalLayout.Multivalued.advice
