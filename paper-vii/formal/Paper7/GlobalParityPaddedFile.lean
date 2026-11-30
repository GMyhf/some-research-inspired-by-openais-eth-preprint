import Paper7.GlobalParityPermissionBits

/-! One fixed binary transducer takes only the original square adjacency
word. It obtains both host dimensions by scanning the input and public
powers, then writes every negative and positive permission sign. -/
namespace Paper7.GlobalParityPaddedFile
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open DNNF.Explicit.PinnedFile GlobalParityPrintedPadding GlobalParitySquareSource
def D:Term 4:=(index (k:=1)).up.up
def Q:Term 4:=(index (k:=2)).up
def V:Term 4:=index.minus (.constant 2)
def L:Term 4:=lengthTerm.up.up.up
def pen:ReadPlan 4:=GlobalParityPermissionBits.grid_ D V (Q.times Q) (L.plus (.constant 1)) L
def plan:ReadPlan 2:=GlobalParityDimensionPlan.both index pen
def addr (i j:Fin d):Fin (d*d):=finProdFinEquiv (i,j)
theorem addr_val (i j:Fin d):(addr i j).val=i.val*d+j.val:=by change j.val+d*i.val=_;ring
def graph {d:ℕ} (x:Fin (d*d)→Bool) (i j:Fin d):Bool:=x (addr i j)
def file {d:ℕ} (x:Fin (d*d)→Bool):=GlobalParityPermissionBits.word (size d) ((q d)^2)
  (GlobalParityPaddingGraph.bit d (extra d) (GlobalParityPaddedCount.total (graph x)))
theorem under {d:ℕ} (x:Fin (d*d)→Bool) (i j:ℕ) (hi:i<d) (hj:j<d):
    ram d x (i*d+j:ℕ)=GlobalParityPaddedCount.total (graph x) i j:=by
  let u:Fin d:=⟨i,hi⟩;let v:Fin d:=⟨j,hj⟩
  rw [GlobalParityPaddedCount.total,dif_pos ⟨hi,hj⟩]
  change ram d x (i*d+j:ℕ)=x (addr u v)
  rw [←show (addr u v).val=i*d+j from addr_val u v];exact (cells d x).2.2 _
theorem stable {G H:ℕ→ℕ→Bool} (pos:0<d) (ok:∀i<d,∀j<d,G i j=H i j) (k i j:ℕ):
    GlobalParityPaddingGraph.bit d k G i j=GlobalParityPaddingGraph.bit d k H i j:=by
  unfold GlobalParityPaddingGraph.bit;by_cases a:i<d
  · rw [if_pos a,if_pos a,ok i a 0 pos];by_cases b:j<d
    · rw [if_pos b,if_pos b,ok i a j b]
    · rw [if_neg b,if_neg b]
  · rw [if_neg a,if_neg a]
theorem signs {d:ℕ} (pos:0<d) (x:Fin (d*d)→Bool):Raw.original (GlobalParitySquareSource.source plan) (input d x)=file x:=by
  let v:=env d;let M:=ram d x
  let w:=extend (extend v (q d)) (size d+2)
  have measured:index.eval v=d:=index_value .. 
  have a:D.eval w=d:=by simp only [D,w,Term.lifted,measured]
  have b:Q.eval w=q d:=by simp only [Q,w,Term.lifted,index_value]
  have p:V.eval w=size d:=by change (size d+2)-2=size d;omega
  have h:L.eval w=d*d:=by simp only [L,w,v,env,Term.lifted];rfl
  have l: (L.plus (.constant 1)).eval w=d*d+1:=congrArg (·+1) h
  have cap:V.eval w=D.eval w+extra d:=p.trans (a ▸ (parameters d).2.2.2.symm)
  rw [bits_,plan,GlobalParityDimensionPlan.original,measured]
  change pen.bits w M=file x
  rw [pen,GlobalParityPermissionBits.source D V (Q.times Q) (L.plus (.constant 1)) L w M (extra d) cap
      (l ▸ (cells d x).2.1) (h ▸ (cells d x).1),a,p,Term.times_value,b]
  unfold file;rw [pow_two]
  apply GlobalParityPermissionBits.map_;intro i _ j _;exact stable pos (fun i a j b=>under x i j a b) _ _ _
theorem ordinary:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin M o f (fun n=>C*(n+1)^e) ∧
    ∀d:ℕ,0<d→∀x:Fin (d*d)→Bool,f (input d x)=Fields.word (file x):=by
  let s:=GlobalParitySquareSource.source plan
  obtain ⟨C,e,run_⟩:=Raw.files s
  exact ⟨Raw.machine s,Raw.port s,fun x=>Fields.word (Raw.original s x),C,e,run_,fun _ pos x=>congrArg Fields.word (signs pos x)⟩
#print axioms signs
#print axioms ordinary
end Paper7.GlobalParityPaddedFile
