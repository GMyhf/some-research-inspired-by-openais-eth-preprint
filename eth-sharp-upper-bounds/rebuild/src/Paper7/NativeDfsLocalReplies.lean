import Paper7.NativeDfsLocalKindFields
/-! Each genuine original vertex is queried at its creation precision
exactly once. The subsequent conversion consumes the real entire
word; the caller cannot request new high bits from the original
evaluator or call a created packet at a new precision. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.LocalCall
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open FinitePrecision PermissionJetRingRegisters PermissionCoordinateInput Polynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

structure RootEntry where
  f:TruncatedProbeMenu.Base[X]
  monic:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  p:ℕ
  w:ℕ
  ell:ℕ
  fits:p≤w
  descriptor:List Bool
  id:List Bool
  ports:List Bool
  coefficients:ℕ→FinitePrecision.Word p

def RootEntry.metadata (x:RootEntry):Metadata:=⟨x.p,x.w,x.ell,x.n+1,x.descriptor,x.id,x.ports⟩
def RootEntry.answer (x:RootEntry):List Bool:=words x.p x.ell x.coefficients
def RootEntry.result (x:RootEntry):List Bool:=xBlock x.w x.ell (x.n+1)
  (array x.f x.monic x.deg (RootWord.lift x.f x.w x.ell x.coefficients))

theorem root (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∀(x:RootEntry) (t W:ℕ),
    FileCall.Returns D d (Fields.word x.metadata.request) (Fields.word x.answer) t W→
    let cost:=A*((x.metadata.file false).length+x.answer.length+1)^e
    ∃u≤cost+t,FileCall.Returns Z o (Fields.word (x.metadata.file false)) (Fields.word x.result) u (cost+W):=by
  obtain ⟨D',r,F,C,k,clk,words_⟩:=RootWord.ordinary
  have post:= (convertInput false RootEntry.metadata RootEntry.answer).raw clk
    (fun x:RootEntry=>words_ x.f x.monic x.n x.deg x.p x.w x.ell x.coefficients x.fits)
  exact callback ((prepared false).reindex RootEntry.metadata) post D d

structure CreatedEntry where
  f:TruncatedProbeMenu.Base[X]
  monic:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  p:ℕ
  w:ℕ
  ell:ℕ
  fits:p≤w
  descriptor:List Bool
  id:List Bool
  ports:List Bool
  entry:AlgebraWord f p ell

def CreatedEntry.metadata (x:CreatedEntry):Metadata:=⟨x.p,x.w,x.ell,x.n+1,x.descriptor,x.id,x.ports⟩
def CreatedEntry.answer (x:CreatedEntry):List Bool:=xBlock x.p x.ell (x.n+1) (array x.f x.monic x.deg x.entry)
def CreatedEntry.result (x:CreatedEntry):List Bool:=xBlock x.w x.ell (x.n+1)
  (array x.f x.monic x.deg (FrozenInput.canonical x.f x.monic x.deg x.w x.entry))

theorem created (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∀(x:CreatedEntry) (t W:ℕ),
    FileCall.Returns D d (Fields.word x.metadata.request) (Fields.word x.answer) t W→
    let cost:=A*((x.metadata.file true).length+x.answer.length+1)^e
    ∃u≤cost+t,FileCall.Returns Z o (Fields.word (x.metadata.file true)) (Fields.word x.result) u (cost+W):=by
  obtain ⟨D',r,F,C,k,clk,words_⟩:=FrozenInput.ordinary
  have post:= (convertInput true CreatedEntry.metadata CreatedEntry.answer).raw clk
    (fun x:CreatedEntry=>words_ x.f x.monic x.n x.deg x.p x.w x.ell x.entry x.fits)
  exact callback ((prepared true).reindex CreatedEntry.metadata) post D d
end Paper7.NativeDfsLeaf.LocalCall
#print axioms Paper7.NativeDfsLeaf.LocalCall.root
#print axioms Paper7.NativeDfsLeaf.LocalCall.created
