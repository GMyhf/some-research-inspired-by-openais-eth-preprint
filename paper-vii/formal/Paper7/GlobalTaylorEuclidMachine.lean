import Paper7.GlobalTaylorScalarBits
import Paper7.NativeEuclidSequence
import Paper7.AlgebraPermissionDivisionMachine

/-! A single physical binary-tape program carries out the actual Euclid
normalization used to print origin constants. The padded public workspace
is quadratic in the temporary width. The same division kernel supplies
both of the exact final magnitude quotients. -/
namespace Paper7.GlobalTaylor.ScalarBits.Machine
open NativeRational NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def w_:Term 1:=.var 0
def rounds:Term 1:=(Term.constant 2).times w_
def place:Term 1:=w_.times rounds
def scratch:Term 1:=place.plus rounds
def family:Family 1:=NativeEuclidLoop.program w_ place (.constant 0) scratch rounds
def addr (w:ℕ):ℕ:=w*(2*w)
def data_ (w x y:ℕ):List Bool:=List.replicate (addr w) false++BitStream.low w x []++BitStream.low w y []
def params (w:ℕ):Fin 1→ℕ:=fun _=>w

theorem data_length (w x y:ℕ):(data_ w x y).length=2*w*w+2*w:=by simp [data_,addr,BitStream.low_length];ring

theorem views (w x y:ℕ):
    view (memory (data_ w x y)) (addr w) w=BitStream.low w x [] ∧
    view (memory (data_ w x y)) (addr w+w) w=BitStream.low w y []:=by
  let a:=List.replicate (addr w) false;let b:=BitStream.low w x [];let c:=BitStream.low w y []
  have full:=memory_view (data_ w x y)
  change view _ 0 (a++b++c).length=a++b++c at full
  rw [List.append_assoc] at full
  have v:=view_split _ 0 a (b++c) full
  have z:=view_split _ (0+a.length) b c v.2
  simpa [a,b,c,BitStream.low_length] using z

theorem physical:∃C e:ℕ,∀w x y:ℕ,x<2^w→y<2^w→
    let file:=RawFamily.file (params w) (data_ w x y)
    ∃t,t≤C*(file.length+1)^e ∧
      let z:=WordSimulation.MultiTape.run (RawFamily.machine family (by decide)) (RawFamily.boot family (by decide) file) t
      let out:=fun j=>z.tape (RawFamily.memory family) j 0
      view out (addr w) w=BitStream.low w (x.gcd y) [] ∧
      (RawFamily.machine family (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read z))=none:=by
  obtain ⟨C,e,all_⟩:=RawFamily.physical family (by decide)
  refine ⟨C,e,?_⟩;intro w x y hx hy
  obtain ⟨t,time,mem,stop⟩:=all_ (params w) (data_ w x y)
  rw [RawFamily.native_memory] at mem
  have inp:=views w x y
  have ew:w_.eval (params w)=w:=rfl
  have er:rounds.eval (params w)=2*w:=by simp [rounds,Term.times_value,ew,Term.eval]
  have ep:place.eval (params w)=addr w:=by rw [place,Term.times_value,ew,er];rfl
  have es:scratch.eval (params w)=addr w+2*w:=by change place.eval _+rounds.eval _=_;rw [ep,er]
  have v:=(NativeEuclidLoop.executed w_ place (.constant 0) scratch rounds (params w) (memory (data_ w x y)) x y hx hy
    (by rw [ew,er,ep];exact Nat.zero_add _ |>.le) (by rw [ew,ep,es])
    (by rw [ew,ep];exact inp.1) (by rw [ew,ep];exact inp.2)).2.2.1
  rw [ep,ew,er] at v
  have g:=gcdLoop_correct w x y hy
  change (euclidRun x y (2*w)).1=x.gcd y at g
  refine ⟨t,time,?_,stop⟩
  rw [funext mem];exact g ▸ v

end Paper7.GlobalTaylor.ScalarBits.Machine
#print axioms Paper7.GlobalTaylor.ScalarBits.Machine.physical
