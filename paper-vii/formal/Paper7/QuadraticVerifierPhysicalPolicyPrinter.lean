import Paper7.QuadraticVerifierPhysicalPolicySelect
import Paper7.QuadraticVerifierPhysicalGateRaw
import Paper7.QuadraticVerifierPhysicalGateCounting

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter ReductionLanguages

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def cost (p : Program (Gate (Fin w)) g) (o : Fin g):=w+(Code.write (circuit p o)).length
def output := selectionAt (slots lengthParam) (saved lengthParam)
def program:=scan lengthParam
def writer:OutputMachine:=normalizer.thenRun (familyRig program output)

theorem computed (p : Program (Gate (Fin w)) g) (o : Fin g):FamilyFile.original program output (Fields.word (listedFile (bare p o)))=(marked p o).spelling:=by
  let s:=bare p o;let x:=Fields.word (listedFile s);let v:=fun _:Fin 1=>x.1
  change FamilyFile.result (scan lengthParam) (selectionAt (slots lengthParam) (saved lengthParam)) v (Streaming.sym false (Fields.bits (Fields.word (listedFile s))))=_
  rw [Fields.bits_word,select_read];have dim:lengthParam.eval v=s.prefix_:=rfl
  have h:=selected lengthParam v (memory (listedFile s)) p o dim (fun _ _=>rfl)
  simpa only [Saved,(common_values lengthParam v).1,(common_values lengthParam v).2.1,dim] using h

def Generated (P : OutputMachine):Prop:=∃K e : ℕ,∀{w g : ℕ}(p : Program (Gate (Fin w)) g)(o : Fin g),
    P.Has (Fields.word (Code.write (circuit p o))) (Fields.word (marked p o).spelling) (K*(cost p o+1)^e)

theorem change_file (P : OutputMachine) (x y x' y' : Input) (u u' : ℕ) (h:P.Has x y u) (a:x=x') (b:y=y') (c:u≤u'):
    P.Has x' y' u':=by
  subst x';subst y';obtain ⟨t,fee,h,z,cell⟩:=h;exact ⟨t,fee.trans c,h,z,cell⟩

theorem generated_by (F : Family 1) (sel : FamilyFile.Selection 1)
    (correct:∀{w g : ℕ}(p : Program (Gate (Fin w)) g)(o : Fin g),FamilyFile.original F sel (Fields.word (listedFile (bare p o)))=(marked p o).spelling):
    Generated (normalizer.thenRun (familyRig F sel)):=by
  obtain ⟨A,t,files⟩:=FamilyFile.files F sel
  let P:=fun n=>100*(n+2)^2+1+A*(n+2)^t
  have poly:PolyBound P:=by
    let f:=PolyBound.identity.add (PolyBound.constant 2)
    exact ((((PolyBound.constant 100).mul (f.pow 2)).add (PolyBound.constant 1)).add ((PolyBound.constant A).mul (f.pow t)))
  obtain ⟨K,e,bound⟩:=poly;refine ⟨K,e,?_⟩;intro w g p o
  let s:=bare p o;let x:=Fields.word s.spelling;let y:=Fields.word (listedFile s)
  let z:=Fields.word (FamilyFile.original F sel y)
  have left_:normalizer.Has x y (100*(x.1+w+2)^2):=listed_source s
  have right_:(familyRig F sel).Has y z (A*(y.1+1)^t):=files y
  have link:=then_run normalizer (familyRig F sel) x y z _ _ left_ right_
  have w_:x.1+w=cost p o:=by change s.spelling.length+w=_;rw [bare_spelling];exact Nat.add_comm _ _
  have sz:y.1+1=cost p o+2:=by change (listedFile s).length+1=cost p o+2;rw [listed_length,bare_spelling];unfold cost;omega
  apply change_file _ x z _ _ _ _ link (congrArg Fields.word (bare_spelling p o)) (congrArg Fields.word (correct p o))
  rw [w_,sz];exact bound _

theorem generated:Generated writer:=generated_by program output computed

theorem original_bound (p : Program (Gate (Fin w)) g) (o : Fin g):(marked p o).budget+1≤3*(cost p o+1):=by
  let b:=Code.width w g;let s:=(Code.write (circuit p o)).length;let t:=SelectedIndex.count (SelectedPolicy.cut p)
  have sz:s=g*(6+2*b)+4*b+1:=Code.size _
  have tfit:t≤g:=SelectedIndex.count_le _
  have bfit:t*b≤g*(6+2*b):=Nat.mul_le_mul tfit (by omega)
  have gfit:g≤g*(6+2*b):=Nat.le_mul_of_pos_right _ (by omega)
  change (file p o (SelectedPolicy.cut p)).length+w+t+1≤3*(w+s+1)
  rw [(structure_ p o (SelectedPolicy.cut p)).2.2.2];change (g*(6+2*b)+4*b+1+t*b)+w+t+1≤3*(w+s+1);omega

def preprocessor:OutputMachine:=writer.thenRun sourceRig
def Preprocessed (P : OutputMachine):Prop:=∃K e : ℕ,∀{w g : ℕ}(p : Program (Gate (Fin w)) g)(o : Fin g),
  P.Has (Fields.word (Code.write (circuit p o))) (Fields.word (marked p o).records) (K*(cost p o+1)^e)
theorem prepare_by (P Q : OutputMachine) (first : Generated P) (next : InputBounded Q):Preprocessed (P.thenRun Q):=by
  obtain ⟨a,e,make_⟩:=first;obtain ⟨b,f,convert⟩:=next
  let n:=PolyBound.identity.add (PolyBound.constant 1)
  have poly:PolyBound (fun t=>a*(t+1)^e+1+b*(3*(t+1))^f):=
    ((((PolyBound.constant a).mul (n.pow e)).add (PolyBound.constant 1)).add ((PolyBound.constant b).mul (((PolyBound.constant 3).mul n).pow f)))
  obtain ⟨K,h,bound⟩:=poly;refine ⟨K,h,?_⟩;intro w g p o
  let s:=marked p o
  obtain ⟨u,fee,halt,z,bits⟩:=then_run P Q (Fields.word (Code.write (circuit p o))) (Fields.word s.spelling) (Fields.word s.records) _ _ (make_ p o) (convert s)
  exact ⟨u,fee.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (original_bound p o) f)) _).trans (bound _)),halt,z,bits⟩

theorem preprocessed:Preprocessed preprocessor:=prepare_by writer sourceRig generated raw_source

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.generated
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.preprocessed

