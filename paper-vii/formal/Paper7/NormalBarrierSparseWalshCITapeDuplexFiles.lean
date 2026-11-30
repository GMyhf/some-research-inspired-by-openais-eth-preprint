import Paper7.NormalBarrierSparseWalshCITapeDuplexMachine
import Mathlib.Data.List.Induction

/-! File-level invariants for the two external heads and the short
worker. Each microinstruction can change one existing header bit or
append a new bit to the output at its actual right boundary. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open CircuitLanguages.Preparation.Scratch (dataBit)
open QuotientRecovery.Collection.Stream (Worker Glyph Tape put keep localFile)
abbrev Word:=List Bool
def media (x:Word):Tape:=RawWriter.sourceCell (Fields.word x)
def delta (e:Option Bool) (T:Tape) (p:ℤ):Tape:=e.elim T (fun b=>put T p (dataBit b))
theorem updated (e:Option Bool) (T:Tape) (p:ℤ):put T p (edited e (T p))=delta e T p:=by cases e with
  | none=>exact keep ..
  | some b=>rfl

theorem extend (a:Word) (b:Bool):delta (some b) (media a) a.length=media (a++[b]) := by
  have same (l:Word):media l=QuotientRecovery.Collection.Stream.stream l:=funext (fun z=>funext (fun k=>(output_cells l z k).symm))
  rw [same a,same (a++[b])]
  exact QuotientRecovery.Collection.Stream.append_bit a b

theorem replace_at (pre post:Word) (a b:Bool):delta (some b) (media (pre++a::post)) pre.length=media (pre++b::post) := by
  induction post using List.reverseRecOn with
  | nil=>
    change put (media (pre++[a])) _ _=media (pre++[b])
    rw [←extend pre a,←extend pre b];funext z h
    by_cases eq_:z=(pre.length:ℤ) <;> simp [put,delta,eq_]
  | append_singleton post c ih=>
    let A:=pre++a::post
    let B:=pre++b::post
    have eqA:pre++a::(post++[c])=A++[c]:=by simp [A,List.append_assoc]
    have eqB:pre++b::(post++[c])=B++[c]:=by simp [B,List.append_assoc]
    have len:A.length=B.length:=by simp [A,B]
    have diff:(pre.length:ℤ)≠A.length:=by simp [A];omega
    rw [eqA,eqB,←extend,←extend,←len,←show delta (some b) (media A) pre.length=media B from ih]
    funext z h;by_cases left:z=(pre.length:ℤ) <;> by_cases right:z=(A.length:ℤ) <;> simp_all [delta,put]

def snapshot (m:Worker) (ph:Pc) (r:Fin m.q→Bool) (buf:Word) (p:ℤ) (x:Word) (i:ℤ) (y:Word) (j:ℤ):=
  frame ph (localFile m r buf p) (media x) (media y) i j
theorem callee_glyph (m:Worker) (r:Fin m.q→Bool) (buf:Word) (p:ℤ):
    (fun b=>read (localFile m r buf p) (.inr (m.src,b)))=media buf p:=by
  funext b;simp [WordSimulation.MultiTape.read,localFile,media]

theorem quiet_file (m:Worker) (r:Fin m.q→Bool) (buf next:Word) (p:ℤ) (e:Edit)
    (changed:delta e.set_ (media buf) p=media next) :
    let C:=localFile m r buf p
    applyAction (quiet m (read C) e) C=localFile m m.entry_ next (p+displacement e.head) := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;by_cases eq_:i=m.src <;> simp [localFile,quiet,eq_,displacement]
  · funext i z b;by_cases eq_:i=m.src
    · subst i
      have eqFull:=((updated e.set_ (media buf) p).trans changed)
      have val:=congrArg (fun T:Tape=>T z b) eqFull
      simpa only [quiet,applyAction,localFile,WordSimulation.MultiTape.read,Sum.elim_inr,if_pos rfl,put,media] using val
    · simp [quiet,localFile,WordSimulation.MultiTape.read,eq_]

theorem changed (m:Worker) (ph:Pc) (r:Fin m.q→Bool) (buf:Word) (p:ℤ) (x:Word) (i:ℤ) (y:Word) (j:ℤ)
    (e:Edit) (next out:Word) (go:let v:=read (localFile m r buf p)
      dispatch m ph v (media x i) (media y j)=some (enact m v (media x i) (media y j) e))
    (local_:delta e.set_ (media buf) p=media next) (written:delta e.send (media y) j=media out) :
    step (machine m) (snapshot m ph r buf p x i y j)=
      snapshot m e.pc m.entry_ next (p+displacement e.head) x (i+displacement e.take) out (j+displacement e.give) := by
  have h:=(read_frame m ph (localFile m r buf p) (media x) (media y) i j).trans go
  rw [snapshot,Repeat.step_from h,enact,act,quiet_file _ _ _ _ _ _ local_,keep,updated,written]
  rfl

theorem micro (m:Worker) (ph:Pc) (r:Fin m.q→Bool) (buf:Word) (p:ℤ) (x:Word) (i:ℤ) (y:Word) (j:ℤ)
    (e:Edit) (next out:Word) (idle:ph≠19)
    (op:route ph (media buf p) (media x i) (media y j)=some e)
    (local_:delta e.set_ (media buf) p=media next) (written:delta e.send (media y) j=media out) :
    step (machine m) (snapshot m ph r buf p x i y j)=
      snapshot m e.pc m.entry_ next (p+displacement e.head) x (i+displacement e.take) out (j+displacement e.give) :=
  changed m ph r buf p x i y j e next out (by dsimp only;rw [dispatch,if_neg idle,callee_glyph,op];rfl) local_ written

abbrev Walk (m:Worker) (s t:Config (33+m.q) (m.k+2) 2) (n:ℕ):=run (machine m) s n=t
theorem trans {m:Worker} {a b c:Config (33+m.q) (m.k+2) 2} {u v:ℕ} (h:Walk m a b u) (g:Walk m b c v):Walk m a c (u+v):=by
  change run _ _ (u+v)=_;rw [Sequential.run_add,show run (machine m) a u=b from h];exact g

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.micro

