import Paper7.AlgebraPermissionLucasNativeRead
import Paper7.AlgebraPermissionExposedSliceFile

/-! The fixed ordinary transducer receives the complete native
response, together with the public integer dimensions only. Its
accepted output is exactly the indicated number of count bits. -/
namespace Paper7.PermissionLucasFile
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  CircuitLanguages Preparation ReductionLanguages PermissionUniversalPathRead

def s:Term 8:=.var 0
def d:Term 8:=.var 1
def k:Term 8:=.var 2
def b:Term 8:=.var 3
def e:Term 8:=.var 4
def j:Term 8:=.var 5
def h:Term 8:=.var 6
def n:Term 8:=.var 7
def base:Term 8:=PermissionLucasNativeRead.pid s
def family:=PermissionLucasNativeRead.family s k d h (.constant 0) base b e j
def output:=PermissionLucasNativeRead.output s k d h base b e j
def countWidth:=n.plus (.constant 1)
def dimensions (S D K B E J H N:ℕ):Fin 8→ℕ:=![S,D,K,B,E,J,H,N]
def source (S D K B E J H N:ℕ) (x:Word (S+1)):=RawFamily.binarySource (by decide:8≤252) (dimensions S D K B E J H N) (encode (S+1) x)

theorem prefix_ (m:ℤ→Bool) (a w l c:ℕ) (fit:l≤w) (full:view m a w=BitStream.low w c []):
    view m a l=BitStream.low l c []:=by
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le fit
  rw [hz,view_append,NativeBinaryGeometrySplit.low_split] at full
  exact (List.append_inj full (by simp only [view_length,BitStream.low_length,List.length_nil,Nat.add_zero])).1

theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C er:ℕ,PrintsWithin Q o f (fun a=>C*(a+1)^er) ∧
    ∀(S D K B E J H N:ℕ) (x:Word (S+1)) (y:ℤ),N+2≤D →
      2*((2:ℤ)^K*y).natAbs<2^(S+1) → x=(((padding B E J:ℕ):ℤ)*((2:ℤ)^K*y):ℤ) →
      Fields.bits (f (source S D K B E J H N x))=BitStream.low (N+1) (PermissionUniversalPathRead.read (S+1) D K B E J H x) []:=by
  obtain ⟨Q,o,f,C,er,run,ret⟩:=PermissionExposedSliceFile.ordinary family (by decide) output countWidth
  refine ⟨Q,o,f,C,er,run,?_⟩
  intro S D K B E J H N x y long small close
  let v:=dimensions S D K B E J H N;let xs:=encode (S+1) x;let m:=memory xs
  let w:=(PermissionLucasReadResidue.widthT s d h).eval v
  have obs:view m 0 (S+1)=xs:=by have hit:=memory_view xs;rw [show xs.length=S+1 from encode_length _] at hit;exact hit
  have result:=PermissionLucasNativeRead.computed s k d h (.constant 0) base b e j v m x y (by change 0<D;omega)
    small close (by change 0+(S+1)≤S+1;omega) obs
  have wd:w=PermissionLucasBudget.level S D H+1:=congrArg (·+1) (PermissionLucasReadResidue.level_value s d h v)
  have enough:N+1≤w:=by rw [wd];unfold PermissionLucasBudget.level;omega
  exact (ret v xs).trans (prefix_ _ _ w (N+1) _ enough result)

theorem size (S D K B E J H N:ℕ) (x:Word (S+1)):
    (source S D K B E J H N x).1=(2*S+D+K+B+E+J+H+N+2)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dimensions,encode_length];ring

#print axioms ordinary
#print axioms size
end Paper7.PermissionLucasFile
