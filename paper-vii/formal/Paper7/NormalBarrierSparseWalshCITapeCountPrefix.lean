import Paper7.NormalBarrierSparseWalshCITapeParallelStage
import Paper7.NormalBarrierSparseWalshCITapeStageIndex

/-! Constant-state forward passes expose the payload, decrement the
unary count and signal the final iteration on the real loop input. -/
namespace Paper7.NormalBarrier.SparseWalshCI.CountPrefix
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers
def frame (n:ℕ) (payload:Word):=tally n++false::payload
def code (s:Bool):Word:=if s then [true] else []
theorem injective:Function.Injective code:=by intro a b h;cases a <;>cases b <;>simp_all [code]
def cut:FinitePass.Spec Bool:=⟨false,code,rfl,fun s b=>(true,if s then some b else none),fun _=>none⟩
def front:FinitePass.Spec Bool:=⟨false,code,rfl,fun s b=>(true,if s then none else some (!b)),fun _=>none⟩
def header:FinitePass.Spec Bool:=⟨false,code,rfl,fun s b=>if s then (true,none) else (!b,some b),fun _=>none⟩
theorem pass {S:Type} [Finite S] (p:FinitePass.Spec S) (inj:Function.Injective p.code) {α:Type} (s x y:α→Word)
    (eq_:∀a,FinitePass.result p (x a)=y a):LinearPipeline.Stage s x y := by
  obtain ⟨D,o,A,f⟩:=FinitePass.physical p inj
  refine ⟨D,o,A,0,?_⟩;intro a;obtain ⟨u,cu,done_⟩:=f (x a)
  rw [eq_ a] at done_;exact ⟨u,by simpa only [pow_zero,Nat.mul_one] using cu,done_⟩
theorem cut_tail (w:Word):FinitePass.scan cut true w=(true,w):=by
  induction w with | nil=>rfl | cons b w ih=>change ((FinitePass.scan cut true w).1,b::(FinitePass.scan cut true w).2)=_;rw [ih]
theorem trimmed {α:Type} (s w:α→Word) (f:α→Bool):LinearPipeline.Stage s (fun a=>f a::w a) w := by
  apply pass cut injective;intro a;change (FinitePass.scan cut true (w a)).2++[]=w a;rw [cut_tail,List.append_nil]
theorem front_stop (w:Word):FinitePass.scan front true w=(true,[]):=by
  induction w with | nil=>rfl | cons b w ih=>exact ih
theorem header_stop (w:Word):FinitePass.scan header true w=(true,[]):=by
  induction w with | nil=>rfl | cons b w ih=>exact ih
theorem fronted {α:Type} (s x:α→Word) (n:α→ℕ):LinearPipeline.Stage s (fun a=>frame (n a) (x a)) (fun a=>[decide (n a=0)]) := by
  apply pass front injective;intro a;cases e:n a with
  | zero=>change (true::(FinitePass.scan front true (x a)).2)++[]=_;rw [front_stop];rfl
  | succ j=>change (false::(FinitePass.scan front true (frame j (x a))).2)++[]=_;rw [front_stop];rfl
theorem package (n:ℕ) (x:Word):FinitePass.scan header false (frame n x)=(true,tally n++[false]):=by
  induction n with
  | zero=>change ((FinitePass.scan header true x).1,false::(FinitePass.scan header true x).2)=_;rw [header_stop];rfl
  | succ j ih=>change ((FinitePass.scan header false (frame j x)).1,true::(FinitePass.scan header false (frame j x)).2)=_;rw [ih];rfl
theorem head_ {α:Type} (s x:α→Word) (n:α→ℕ):LinearPipeline.Stage s (fun a=>frame (n a) (x a)) (fun a=>tally (n a)++[false]) := by
  apply pass header injective;intro a;change (FinitePass.scan header false (frame (n a) (x a))).2++[]=_;rw [package,List.append_nil]
theorem body {α:Type} (s x:α→Word) (n:α→ℕ):LinearPipeline.Stage s (fun a=>frame (n a) (x a)) x := by
  have inj:Function.Injective LinearPipeline.dropLength.code:=by intro a b h;cases a <;>cases b <;>simp_all [LinearPipeline.dropLength]
  apply pass _ inj;intro a;change (FinitePass.scan LinearPipeline.dropLength false (tally (n a)++false::x a)).2++[]=_
  rw [LinearPipeline.counted,List.append_nil]
theorem controlled {α:Type} {s x y:α→Word} (n:α→ℕ) (advance:LinearPipeline.Stage s x y):
    LinearPipeline.Stage s (fun a=>false::frame (n a+1) (x a)) (fun a=>decide (n a=0)::frame (n a) (y a)) := by
  let f:=fun a=>frame (n a) (x a)
  have unflag:=trimmed s (fun a=>true::f a) (fun _=>false)
  have drop:=trimmed s f (fun _=>true)
  have head:=LinearPipeline.append (fronted s x n) (head_ s x n)
  have step:=LinearPipeline.trans (body s x n) advance
  have both:=LinearPipeline.append head step
  exact LinearPipeline.trans unflag (LinearPipeline.trans drop (LinearPipeline.specialize both id (fun _=>rfl) (fun _=>rfl)
    (fun a=>by simp only [frame,id_eq,List.cons_append,List.append_assoc,List.nil_append])))
end Paper7.NormalBarrier.SparseWalshCI.CountPrefix
#print axioms Paper7.NormalBarrier.SparseWalshCI.CountPrefix.controlled
