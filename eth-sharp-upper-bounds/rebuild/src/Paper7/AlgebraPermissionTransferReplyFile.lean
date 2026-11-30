import Paper7.AlgebraPermissionTransferReturnedWord
import Paper7.AlgebraPermissionTransferPublicFile

/-! The raw response and the actual pin polarities form the whole
Boolean payload of this ordinary bit transducer. The target field is
a centered signed word at the requested interpolation width. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionTransferReplyFile
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

def payload (p n:ℕ) (x:Word p) (bs:ℕ→Bool):List Bool:=encode p x++List.ofFn (fun j:Fin n=>bs j)
def source (p w n:ℕ) (x:Word p) (bs:ℕ→Bool):Input:=RawFamily.binarySource (by decide:3≤252) ![p,w,n] (payload p n x bs)
def read (f:Input→Input) (p w n:ℕ) (x:Word p) (bs:ℕ→Bool):List Bool:=let src:=source p w n x bs
  view (NativeBinary.memory (Fields.bits (f src))) (RawFamily.outputBase src+(p+n)) w
def family:Family 3:=let p:Term 3:=.var 0;let w:Term 3:=.var 1;let n:Term 3:=.var 2;let d:=p.plus n
  PermissionTransferReturnedWord.emit (p.minus (.constant 1)) w (.constant 0) p n d (d.plus w)
theorem printed (v:Fin 3→ℕ):family.rows v=PermissionTransferReturnedWord.code_ (v 0-1) (v 1) 0 (v 0) (v 2) (v 0+v 2) (v 0+v 2+v 1):=by
  simp only [family,PermissionTransferReturnedWord.printed,Term.minus,Term.plus,Term.eval,Bin.eval]

theorem length (p w n:ℕ) (x:Word p) (bs:ℕ→Bool):(source p w n x bs).1=(2*p+w+2*n+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,payload,PermissionCoordinateInput.enc_len]
  ring

theorem input (p n:ℕ) (x:Word p) (bs:ℕ→Bool):let m:=NativeBinary.memory (payload p n x bs)
    view m 0 p=encode p x ∧ ∀i<n,m (p+i:ℕ)=bs i:=by
  let m:=NativeBinary.memory (payload p n x bs)
  obtain ⟨a,b⟩:=view_split m 0 (encode p x) (List.ofFn (fun i:Fin n=>bs i)) (memory_view (payload p n x bs))
  rw [PermissionCoordinateInput.enc_len] at a b
  rw [Nat.zero_add,List.length_ofFn] at b
  exact ⟨a,fun i hi=>view_field m p n _ b ⟨i,hi⟩⟩

theorem normalized:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(p w n:ℕ) (x:Word p) (z:ℤ) (bs:ℕ→Bool),0<p→2*z.natAbs<2^p→
    x=(PermissionTransferPolarityProduct.total p bs n:Word p)*(z:Word p)→ read f p w n x bs=encode w (z:Word w):=by
  obtain ⟨D,out,f,C,e,printer,exec⟩:=RawFamily.array_files family (by decide)
  refine ⟨D,out,f,C,e,printer,?_⟩;intro p w n x z bs hp small eq
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let xs:=payload (k+1) n x bs;let m:=NativeBinary.memory xs
  have bound:z.natAbs<2^k:=by rw [pow_succ] at small;omega
  obtain ⟨raw,flag⟩:=input (k+1) n x bs
  have run_:=PermissionTransferReturnedWord.value k w 0 (k+1) n (k+1+n) (k+1+n+w) m x z bs (by omega) (by omega) le_rfl bound eq raw flag
  have v:=exec ![k+1,w,n] xs (k+1+n) w
  rw [printed] at v
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Nat.add_sub_cancel] at v
  exact v.trans run_.2

#print axioms length
#print axioms normalized
end Paper7.PermissionTransferReplyFile
