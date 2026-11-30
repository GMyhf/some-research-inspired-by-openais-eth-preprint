import Paper7.AlgebraPermissionTransferPublicRun

/-! The fixed ordinary transducer takes only the occurrence count
and the signed response fields. It derives its dimensions, the whole
public integer system and every arithmetic workspace internally. -/
set_option maxHeartbeats 2200000
namespace Paper7.PermissionTransferPublicFile
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferTables PermissionTransferRank PermissionTransferPublicSchedule PermissionTransferReadSource
  PermissionTransferGramOriginal PermissionTransferCombined PermissionGaussianCapacity PermissionTransferReadBudget
  CircuitLanguages ReductionLanguages CNFCloning DefinitionalCNF ExposureSeats PermissionExposedOriginal

def payload (h:ℕ) (Y:Sample h→ℤ):List Bool:=
  PermissionCoordinateInput.words (w_ h) (nrow h) (fun i=>(data_ h Y i:Word (w_ h)))
def source (h:ℕ) (Y:Sample h→ℤ):Input:=RawFamily.binarySource (by decide:1≤252) ![h] (payload h Y)
def read (f:Input→Input) (h:ℕ) (Y:Sample h→ℤ):List Bool:=let src:=source h Y
  view (NativeBinary.memory (Fields.bits (f src))) (RawFamily.outputBase src+output h) (w_ h)

theorem length (h:ℕ) (Y:Sample h→ℤ):(source h Y).1=(h+nrow h*w_ h+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,payload,PermissionCoordinateInput.bytes,add_assoc]

theorem bound (h:ℕ) (Y:Sample h→ℤ):(source h Y).1≤2000*(h+3)^9:=by
  let L:=(h+3)^3
  obtain ⟨r,_,_,w⟩:=PermissionTransferRawSize.sizes h
  change nrow h≤L at r;change w_ h≤205*L^2 at w
  have product:=Nat.mul_le_mul r w
  have hp:h≤L:=by unfold L;nlinarith only [Nat.zero_le h,Nat.zero_le (h^2),Nat.zero_le (h^3)]
  have pos:1≤L:=by change 0<(h+3)^3;positivity
  have big:L≤L^3:=by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide:1≤3)
  rw [length,show (h+3)^9=L^3 by unfold L;ring]
  nlinarith only [product,hp,pos,big]

theorem decoded:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(h count:ℕ) (Y:Sample h→ℤ),count≤2^h→
      sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h Y)=PermissionTransferCramer.den h*(count:ℤ)→
      read f h Y=encode (w_ h) (count:Word (w_ h)):=by
  obtain ⟨D,out,f,C,e,printer,exec⟩:=RawFamily.array_files PermissionTransferPublicSchedule.family (by decide)
  refine ⟨D,out,f,C,e,printer,?_⟩;intro h count Y cnt relation
  let w:=w_ h;let xs:=payload h Y;let m:=NativeBinary.memory xs
  have mem:∀i<nrow h,view m (w*i) w=encode w (data_ h Y i:Word w):=by
    intro i hi
    have v:=PermissionCoordinateInput.field w (nrow h) 0 i (fun z=>(data_ h Y z:Word w)) m hi (memory_view xs)
    simpa only [Nat.zero_add] using v
  have comp:=exec ![h] xs (output h) w;rw [PermissionTransferPublicSchedule.printed] at comp
  exact comp.trans (PermissionTransferPublicRun.result h count (data_ h Y) m cnt relation mem)

variable {V:Type} [Fintype V] [DecidableEq V]
theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(F:CNF V) (three:∀q∈F,q.length≤3) (pol:∀u:Sample (Fintype.card (Position (CNFCloning.encode F))),
      Units (PermissionExposedCramer.geometry F three u).slot→Bool) (n p H dt:ℕ),
      read f (Fintype.card (Position (CNFCloning.encode F))) (PermissionTransferOriginalMachine.given F three pol n p H dt)=
        encode (w_ (Fintype.card (Position (CNFCloning.encode F)))) (Fintype.card {z:V→Bool // Holds F z}:Word (w_ (Fintype.card (Position (CNFCloning.encode F))))):=by
  obtain ⟨D,out,f,C,e,printer,compute⟩:=decoded
  refine ⟨D,out,f,C,e,printer,?_⟩;intro F three pol n p H dt
  exact compute _ _ _ (PermissionTransferOriginalMachine.count_bound F) (PermissionTransferOriginalMachine.cloned F three pol n p H dt)

#print axioms bound
#print axioms decoded
#print axioms ordinary
end Paper7.PermissionTransferPublicFile
