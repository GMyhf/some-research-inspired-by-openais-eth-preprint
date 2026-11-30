import Paper7.NativeDfsExtensionPacket
import Paper7.NativeDfsLocalDispatcher
import Paper7.NativeDfsOriginRingWords

/-! Initial entries and created packets both return every power-basis
coordinate at their actual precision of creation. The dispatcher invokes the
original entry machine or the physical packet calculation, then lifts the
one completed result. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def fullBirth (f : BinaryProfile) (p w : ℕ) (fits : p≤w) (desc id bits : List Bool)
    (x : Element f.toProfile p) : CreatedEntry :=
  ⟨f.f,f.monic,f.n,f.deg,p,w,1,fits,desc,id,bits,x⟩

theorem root_full (D : Decider) (d : Fin D.k) :
    ∃Z : Decider,∃o : Fin Z.k,∃A e : ℕ,∀(x : CreatedEntry) (t W : ℕ),
    FileCall.Returns D d (Fields.word x.metadata.request) (Fields.word x.answer) t W→
    let cost:=A*((x.metadata.file false).length+x.answer.length+1)^e
    ∃u≤cost+t,FileCall.Returns Z o (Fields.word (x.metadata.file false)) (Fields.word x.result) u (cost+W) := by
  obtain ⟨R,r,F,C,k,clk,words_⟩ := FrozenInput.ordinary
  have post := (convertInput false CreatedEntry.metadata CreatedEntry.answer).raw clk
    (fun x : CreatedEntry=>words_ x.f x.monic x.n x.deg x.p x.w x.ell x.entry x.fits)
  exact callback ((prepared false).reindex CreatedEntry.metadata) post D d

def Packet.frozen (c : Packet) (bits : List Bool) (w : ℕ) (grow : c.ticket.issued.w≤w) : CreatedEntry :=
  fullBirth c.ticket.profile c.ticket.issued.w w grow c.ticket.descriptor
    (CircuitEncoding.Code.field c.q.z.B c.p.val) bits (c.create bits).entry

theorem Packet.restored (b : Packet) (bits : List Bool) (w : ℕ) (grow : b.ticket.issued.w≤w) :
    (b.frozen bits w grow).result=data b.ticket.profile.toProfile
      (NativeDfsActive.Placed.reduceAt b.ticket.profile.f w 1 (NativeDfsActive.Placed.birthIntegral
        b.ticket.profile.f b.ticket.profile.monic b.ticket.profile.deg (b.create bits).entry)) := by
  rw [NativeDfsActive.Placed.birth_reduced]
  rfl

theorem root_coordinates (f : BinaryProfile) (p w : ℕ) (grow : p≤w) (desc id bits : List Bool)
    (xs : Fin f.e→FinitePrecision.Word p) :
    let x:=fullBirth f p w grow desc id bits (packWord f.toProfile p xs)
    x.result=data f.toProfile (raised f.toProfile w xs) ∧
    ∀j,coords f.toProfile (raised f.toProfile w xs) j=((xs j).val : FinitePrecision.Word w) :=
  ⟨rfl,raised_coordinates f.toProfile w xs⟩

end Paper7.NativeDfsExtension
