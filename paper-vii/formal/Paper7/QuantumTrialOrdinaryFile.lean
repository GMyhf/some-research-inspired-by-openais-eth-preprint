import Paper7.QuantumTrialPrepared
import Paper7.AlgebraPermissionExposedSliceFile

/-! A fixed terminating ordinary binary transducer decides one stage
of the original fair-bit procedure. Its complete output is two bits,
meaning zero, one, or request the next flip. All balanced arithmetic,
signed squares and reads of the measured coin field are performed. -/
namespace Paper7.QuantumTrialSource
open QuantumTrialProgram QuantumSurd QuantumComparison QuantumDyadic NativeBinary FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def first_:Term 2:=flagAt H T D
def second_:Term 2:=flagAt H T (next H T D)
def outAt:Term 2:=second_.plus (.constant 1)
def collect:Family 2:=.seq (gateTemplate first_ first_ outAt (fun x _=>x))
  (gateTemplate second_ second_ (outAt.plus (.constant 1)) (fun x _=>x))
def full:Family 2:=.seq prepared (.seq (dual H T key D) collect)
def file (h:ℕ) (p a:Pair) (bs:List Bool):Input:=RawFamily.binarySource (by decide:2≤252) (params h bs.length) (original h p a bs)
def decide_ (flags:List Bool):Decision:=match flags with
  | true::_=>.zero | false::true::_=>.one | _=>.more
theorem ordinary:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin M o f (fun L=>C*(L+1)^e) ∧
    ∀(h:ℕ) (p a:Pair) (bs:List Bool), (∀b,(data_ p b).natAbs≤2^h)→(∀b,(data_ a b).natAbs≤2^h)→
    let out:=Fields.bits (f (file h p a bs));let t:=bs.length;let j:=extendIndex 0 bs
    out=[compare (scale (j+1) p) (scale (2^t) a),compare (scale (2^t) a) (scale j p)] ∧
      decide_ out=cell p a t j:=by
  obtain ⟨M,o,f,C,e,run_,val⟩:=PermissionExposedSliceFile.ordinary full (by decide) outAt (.constant 2)
  refine ⟨M,o,f,C,e,run_,?_⟩;intro h p a bs psmall asmall
  let t:=bs.length;let j:=extendIndex 0 bs;let v:=params h t;let m:=memory (original h p a bs)
  let m1:=rows 0 m (prepared.rows v);let m2:=rows 0 m1 ((dual H T key D).rows v)
  let u:=compare (scale (j+1) p) (scale (2^t) a);let b:=compare (scale (2^t) a) (scale j p)
  have seed:=generated h p a bs
  have stages_:=both H T key D v m1 p a j (padded bs).2 psmall asmall seed.1 seed.2
  have left:m2 (first_.eval v)=u:=stages_.2.1
  have right:m2 (second_.eval v)=b:=stages_.2.2
  let m3:=rows 0 m2 ((gateTemplate first_ first_ outAt (fun x _=>x)).rows v)
  have r0:=ResidueVerdict.singleton first_ first_ outAt (fun x _=>x) v m2
  have r1:=ResidueVerdict.singleton second_ second_ (outAt.plus (.constant 1)) (fun x _=>x) v m3
  have f0:=r1.2 (outAt.eval v) (by change _<_+1;omega)
  have f1:=r0.2 (second_.eval v) (by change _<_+1;omega)
  have out_:=val v (original h p a bs)
  change Fields.bits (f (file h p a bs))=view _ _ 2 at out_
  simp only [full,collect,Family.rows,rows_append] at out_
  have digits:Fields.bits (f (file h p a bs))=[u,b]:=by
    rw [out_];change _::(_::[])=_
    exact congrArg₂ List.cons (f0.trans (r0.1.trans left)) (congrArg (fun z=>[z]) (r1.1.trans (f1.trans right)))
  refine ⟨digits,?_⟩
  rw [digits];change decide_ [u,b]=(if u then Decision.zero else if b then .one else .more)
  cases u <;>cases b <;>rfl
theorem stage_length (h:ℕ) (p a:Pair) (bs:List Bool):
    (file h p a bs).1=8*(h+bs.length+(4*width_ h bs.length+bs.length)+1):=by
  change (RawFamily.file (params h bs.length) (original h p a bs)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,original,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,length_words]
  change (h+bs.length+(4*width_ h bs.length+bs.length)+1)*8=_
  ring
#print axioms ordinary
end Paper7.QuantumTrialSource
