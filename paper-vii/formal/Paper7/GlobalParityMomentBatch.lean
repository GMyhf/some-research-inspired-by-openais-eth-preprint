import Paper7.GlobalParityMomentPrepare
import Paper7.GlobalParityMomentMenu
import Paper7.NativeDfsPolynomialBatch
import Paper7.NativeDfsParameterTuple

/-! One ordinary transducer starts with the original public input and
two unary sizes. It prints all tagged permission queries in advance in
row-major order. Both enumeration bounds and the decoded moment and
coordinate indices are measured by actual ordinary programs. -/
noncomputable section
namespace Paper7.GlobalParityMoment
set_option maxHeartbeats 800000
open NativeDfsControl NativeDfsControl.Files NativeDfsBatch GlobalParityBinaryTower NativePublicNumbers PermissionFixedPhysicalMap
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
structure Task where
  x:Input
  n:ℕ
  t:ℕ
  pos:0<n
  ambiguity:2≤t
def Task.m (q:Task):=width (level q.n)
def Task.total (q:Task):=(2*q.t-1)*q.m
def Task.file (q:Task):=Files.pair (tuple (![q.n,q.t])) (Fields.bits q.x)
abbrev Index:=Σq:Task,Fin q.total
def selected (z:Index):Probe:=⟨z.1.x,z.1.n,z.1.pos,z.2.val/z.1.m,⟨z.2.val%z.1.m,Nat.mod_lt _ (z.1.pos.trans_le (widths _ z.1.pos).1)⟩⟩
def indexed (z:Index):=Files.pair z.1.file (tally z.2.val)
theorem budget (q:Task):0<q.total:=Nat.mul_pos (by have:=q.ambiguity;omega) (q.pos.trans_le (widths _ q.pos).1)
theorem ordinal (q:Task) (j:Fin (2*q.t-1)) (a:Fin q.m):
    ∃!u:Fin q.total,(selected ⟨q,u⟩).j=j.val ∧ (selected ⟨q,u⟩).a=a:=by
  have h:0<q.m:=q.pos.trans_le (widths _ q.pos).1
  let t:Fin q.total:=⟨j.val*q.m+a.val,by change _<(2*q.t-1)*q.m;have b:=Nat.mul_le_mul_right q.m j.isLt;rw [Nat.succ_mul] at b;omega⟩
  have one: (selected ⟨q,t⟩).j=j.val:=by change (j.val*q.m+a.val)/q.m=j.val;rw [Nat.mul_comm j.val,Nat.mul_add_div h,Nat.div_eq_of_lt a.isLt,Nat.add_zero]
  have two: (selected ⟨q,t⟩).a=a:=by apply Fin.ext;change (j.val*q.m+a.val)%q.m=a.val;simp [Nat.mod_eq_of_lt a.isLt]
  refine ⟨t,⟨one,two⟩,?_⟩;intro u eq;apply Fin.ext;change u.val=j.val*q.m+a.val
  have mod_:u.val%q.m=a.val:=congrArg Fin.val eq.2
  have div_:u.val/q.m=j.val:=eq.1
  have back:=Nat.div_add_mod u.val q.m;rw [mod_,div_,Nat.mul_comm] at back;exact back.symm

theorem numbers (j:Fin 2):Prints Task.file (fun z=>tally ((![z.n,z.t]:Fin 2→ℕ) j)):=
  (copy Task.file).first.then_ (tuple_field (fun z:Task=>![z.n,z.t]) j)
theorem total_file:Prints Task.file (fun z=>tally z.total):=by
  have m:=dyadic_from Task.file Task.n Task.pos (numbers 0)
  apply (op2 Task.file Task.t Task.m (numbers 1) m ((((Term.constant 2).times (.var 0)).minus (.constant 1)).times (.var 1))).congr
  intro z;simp only [Term.times_value,Term.minus,Term.eval,Bin.eval,Task.total];rfl
theorem print_selected:Prints indexed (fun z=>Fields.bits (requestInput (selected z))):=by
  have copy_:=copy indexed
  have fst_:Prints indexed (fun z=>z.1.file):=copy_.first
  have a:Prints indexed (fun z=>tally z.2.val):=copy_.second
  have n:Prints indexed (fun z=>tally z.1.n):=fst_.then_ ((numbers 0).reindex Sigma.fst)
  have m:=dyadic_from indexed (fun z=>z.1.n) (fun z=>z.1.pos) n
  have j:=quotient_from indexed (fun z=>z.2.val) (fun z=>z.1.m) (fun z=>z.1.pos.trans_le (widths _ z.1.pos).1) a m
  have prod:Prints indexed (fun z=>tally (z.1.m*(z.2.val/z.1.m))):=by
    apply (op2 indexed _ _ m j ((Term.var 0).times (.var 1))).congr;intro z;rw [Term.times_value];rfl
  have mod_:Prints indexed (fun z=>tally (z.2.val%z.1.m)):= (op2 indexed _ _ a prod ((Term.var 0).minus (.var 1))).congr (fun z=>by
    apply congrArg tally;change z.2.val-z.1.m*(z.2.val/z.1.m)=z.2.val%z.1.m;have:=Nat.mod_add_div z.2.val z.1.m;omega)
  exact prepared indexed selected fst_.second n j mod_

def part (f:Probe→Input) (q:Task) (j:ℕ):Word:=if h:j<q.total then Files.pair (Fields.bits (f (selected ⟨q,⟨j,h⟩⟩))) [] else []
theorem printed_all (V:Verifier):∃f:Probe→Input,
    (∀r,GlobalParityWholeRequest.Answers (f r) (sample V r.x r.n r.j r.a).val) ∧
    Computes Task.file (fun q=>collected (part f q) q.total):=by
  obtain ⟨f,compute,answers,_⟩:=menu V
  have each_:Computes indexed (fun z=>Fields.bits (f (selected z))):=
    print_selected.computes.then_ ((costed _ _ compute).reindex selected)
  have tagged:Computes indexed (fun z=>part f z.1 z.2.val):=
    (each_.both (constant indexed []).computes).congr (fun z=>by simp [part,z.2.isLt])
  have files:=Computes.batch Task.file Task.total (part f) budget tagged
  exact ⟨f,answers,((copy Task.file).both total_file).computes.then_ files⟩
#print axioms ordinal
#print axioms printed_all
end Paper7.GlobalParityMoment
end
