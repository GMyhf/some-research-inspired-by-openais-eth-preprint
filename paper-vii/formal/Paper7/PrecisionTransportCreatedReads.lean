import Paper7.NativeDfsPostedCreation
import Paper7.NativeDfsStoredCreationWork
import Paper7.NativeDfsCreationPrecision

/-! Access an original packet at the precision recorded at its birth.
The ordinary caller writes the source-selected representative at the
working precision. Public records, response bytes and every repeated
invocation carry their own charges. -/
noncomputable section
namespace Paper7.NativeRow.CreationAccess
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Classical
structure Visit where
  birth:Birth
  ports:Files.Word
  ordered:ports.length=birth.ports.length
  width:ℕ
  fits:birth.z.w≤width
abbrev job (v:Visit):=v.birth.meta v.ports v.width v.fits
def computation (C e A d:ℕ) (v:Visit):ℕ:=
  let x:=job v;let c:=v.birth.create v.ports
  (c.count+1)*(C*(x.metadata.request.length+1)^e)+A*((x.metadata.file true).length+x.answer.length+1)^d
def cellCharge (C e A d:ℕ) (v:Visit):ℕ:=
  computation C e A d v+(job v).metadata.request.length+((job v).metadata.file true).length+(job v).result.length
theorem calls:∃D:Decider,∃o:Fin D.k,∃C e A d:ℕ,∀v:Visit,∃t≤computation C e A d v,
    let x:=job v
    FileCall.Returns D o (Fields.word (x.metadata.file true)) (Fields.word x.result) t
      (A*((x.metadata.file true).length+x.answer.length+1)^d+C*(x.metadata.request.length+1)^e):=by
  obtain ⟨Z,z,C,e,birth⟩:=Birth.ordinary
  obtain ⟨D,o,A,d,emit⟩:=LocalCall.created Z z
  refine ⟨D,o,C,e,A,d,?_⟩;intro v;let x:=job v;let cost:=C*(x.metadata.request.length+1)^e
  obtain ⟨t,ht,read_⟩:=birth v.birth v.ports v.width v.fits v.ordered
  obtain ⟨u,hu,done_⟩:=emit x t cost read_
  let rest:=A*((x.metadata.file true).length+x.answer.length+1)^d
  change u≤rest+t at hu
  change t≤((v.birth.create v.ports).count+1)*cost at ht
  refine ⟨u,?_,done_⟩;change u≤((v.birth.create v.ports).count+1)*cost+rest;omega
def bill (C e A d:ℕ) (history:List Visit):ℕ:=(history.map (cellCharge C e A d)).sum
theorem summed {T:Type} (f g:T→ℕ) (h:∀v,f v≤g v) (xs:List T):(xs.map f).sum≤(xs.map g).sum:=by
  induction xs with
  | nil=>exact Nat.le_refl 0
  | cons x xs ih=>exact Nat.add_le_add (h x) ih
theorem repeated:∃D:Decider,∃o:Fin D.k,∃C e A d:ℕ,∃ticks:Visit→ℕ,
    (∀v,let x:=job v
      FileCall.Returns D o (Fields.word (x.metadata.file true)) (Fields.word x.result) (ticks v)
        (A*((x.metadata.file true).length+x.answer.length+1)^d+C*(x.metadata.request.length+1)^e)) ∧
    ∀visits:List Visit,(visits.map (fun v=>ticks v+(job v).metadata.request.length+
       ((job v).metadata.file true).length+(job v).result.length)).sum≤bill C e A d visits:=by
  obtain ⟨D,o,C,e,A,d,run_⟩:=calls
  choose ticks time actual using run_
  refine ⟨D,o,C,e,A,d,ticks,actual,?_⟩;intro vs
  apply summed _ _ (fun v=>?_ ) vs
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (time v) _) _) _
theorem packet_enumeration (v:Visit):
    let s:=v.birth.q.s;let w:=v.birth.z.w
    (v.birth.create v.ports).count≤2^(2^s.a*(s.a+1+(w-1).size+1)):=by
  let d:=v.birth.create v.ports;let s:=v.birth.q.s
  have row_:=Storage.row_slots d.req.tile d.p d.g
  have bits:PacketCount.bits d.d.val d.K≤s.a+1+(v.birth.z.w-1).size+1:=by
    unfold PacketCount.bits;apply Nat.add_le_add_right;apply Nat.add_le_add_right;exact Nat.add_le_add_right v.birth.q.d.isLt.le 1
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul row_ bits)
theorem original_interval {g:NativeDfsActive.OriginalGraph} {C c:ℕ} (v:Visit)
    (issued:NativeDfsActive.Storage.Issued g C c v.birth.z):
    ((v.birth.create v.ports).count:ℝ)≤(2:ℝ)^((Storage.creationFactor C c:ℝ)*CircuitBlocks.fee g.s g.delta):=
  Storage.creation v.birth issued v.ports
end Paper7.NativeRow.CreationAccess
#print axioms Paper7.NativeRow.CreationAccess.repeated
