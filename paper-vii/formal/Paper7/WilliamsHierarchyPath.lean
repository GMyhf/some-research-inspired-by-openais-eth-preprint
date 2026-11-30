import Paper7.WilliamsHierarchyUniversal
import Paper7.NativeValueTotalFile
import Paper7.NativeDfsRootDirectFile

/-! A supplied branch string specifies one real nondeterministic path.
The zipper archive grows by at most one cell per tape and step. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitRace MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files CircuitLanguages

structure Start where
  p : Program
  input : Word
namespace Start
def file (u:Start):Word:=pair u.p.file u.input
def config (u:Start):Configuration u.p.D.q u.p.D.k:=Configuration.initial u.p.D u.input
def width (u:Start):=u.p.D.k
theorem initial:Computes file (fun u=>u.config.file):=by
  have pg:Computes file (Program.file∘Start.p):=(copy file).computes.first
  have count:N file width:=pg.then_ ((Program.field 1).reindex Start.p)
  let source:=key file (n:=width)
  have head:N source (fun z=>z.2.val):=(copy source).computes.second
  have x:Computes source (fun z:Item width=>z.1.input):=(copy source).computes.first.second
  have cells:Computes source (fun z:Item width=>(z.1.config.tapes z.2).file):=by
    apply (Loops.choose (equals head (const source 0)) (x.then_ (Tape.load_printed.computes.reindex (fun z:Item width=>z.1.input)))
      (constant source Tape.empty.file).computes).congr
    intro z;change (if decide (z.2.val=0) then (Tape.load z.1.input).file else Tape.empty.file)=_
    by_cases h:z.2.val=0 <;>simp [config,Configuration.initial,h]
  have out:=Records.table file width (fun z i=>(z.config.tapes i).file) count cells
  apply (pg.second.first.both out).congr;intro u;rw [records_words];rfl
end Start

namespace Path
def go (p:Program) (s:Configuration p.D.q p.D.k) (v:Word):Configuration p.D.q p.D.k:=
  v.foldl (fun c b=>(Tick.mk p c b).next) s
theorem represents (p:Program) (C:Config p.D.q p.D.k 2) (s:Configuration p.D.q p.D.k) (h:Represents C s) (v:Word):
    Represents (p.follow C v) (go p s v):=by
  induction v generalizing C s with|nil=>exact h|cons b v ih=>exact ih _ _ ((Tick.mk p s b).next_rep C h)
def occupied (t:Tape):ℕ:=t.left.length+t.right.length+1
theorem update_size (t:Tape) (a:Cell) (d:Fin 3):occupied (t.update a d)≤occupied t+1:=by
  cases t with|mk l a r=>fin_cases d <;>simp [occupied,Tape.update,Tape.put,Tape.move,Tape.leftward,Tape.rightward] <;> omega
theorem next_size (x:Tick) (i:Fin x.p.D.k):occupied (x.next.tapes i)≤occupied (x.s.tapes i)+1:=by
  unfold Tick.next;cases x.action with|none=>exact Nat.le_succ _|some v=>exact update_size .. 
theorem archive (p:Program) (C:Configuration p.D.q p.D.k) (v:Word) (i:Fin p.D.k):
    occupied ((go p C v).tapes i)≤occupied (C.tapes i)+v.length:=by
  induction v generalizing C with
  | nil=>simp [go]
  | cons b v ih=>let x:Tick:=⟨p,C,b⟩;have one:=next_size x i;have tail:=ih x.next
                 change occupied (x.next.tapes i)≤occupied (C.tapes i)+1 at one
                 change occupied ((go p x.next v).tapes i)≤_;rw [List.length_cons];omega
end Path

structure Trial extends Start where
  branch : Word
namespace Trial
def raw (u:Trial):Word:=pair u.p.file (pair u.input u.branch)
def rounds (u:Trial):ℕ:=u.branch.length+1
def at_ (u:Trial) (j:ℕ):Configuration u.p.D.q u.p.D.k:=Path.go u.p u.config (u.branch.take j)
def frame (u:Trial) (j:ℕ):Word:=pair u.p.file (pair (u.at_ j).file (u.branch.drop j))
def finalTick (u:Trial):Tick:=⟨u.p,u.at_ u.rounds,false⟩
theorem last_rep (u:Trial):Represents (u.p.observed (Fields.word u.input) u.branch) u.finalTick.s:=by
  have e:u.branch.take u.rounds=u.branch:=List.take_of_length_le (Nat.le_succ _)
  change Represents _ (Path.go _ _ (u.branch.take u.rounds));rw [e]
  exact Path.represents _ _ _ (Configuration.initial_represents _ _) _
theorem dimensions (u:Trial):u.p.D.q≤u.raw.length ∧ u.p.D.k≤u.raw.length ∧
    u.input.length≤u.raw.length ∧ u.branch.length≤u.raw.length ∧ u.p.file.length≤u.raw.length:=by
  have h (i:Fin 4):u.p.fields i≤(tuple u.p.fields).length:=NativeDfsActive.Direct.tuple_extent _ i
  have q:=h 0;have k:=h 1
  change u.p.D.q≤_ at q;change u.p.D.k≤_ at k
  simp only [raw,Program.file,NativeDfsLeaf.Product.pair_size] at *;omega
theorem budget (u:Trial) (j:ℕ): (u.frame j).length≤100*(u.raw.length+1)^2:=by
  obtain ⟨q,k,x,b,f⟩:=u.dimensions
  have cell (i:Fin u.p.D.k):Path.occupied ((u.at_ j).tapes i)≤u.input.length+u.branch.length+1:=by
    have h:=Path.archive u.p u.config (u.branch.take j) i
    have ini:=Tape.window_size _ _ _ _ (Configuration.initial_window u.p.D u.input 0 i)
    change Path.occupied (u.config.tapes i)≤_ at ini
    simp only [Nat.mul_zero,Nat.add_zero] at ini
    change Path.occupied ((u.at_ j).tapes i)≤_ at h
    have len: (u.branch.take j).length≤u.branch.length:=by simp
    omega
  have fs:=Configuration.file_size (u.at_ j) _ cell
  have vol:=Nat.mul_le_mul k (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (show u.input.length+u.branch.length+1≤u.raw.length+u.raw.length+1 by omega)) 3)
  simp only [frame,NativeDfsLeaf.Product.pair_size,List.length_drop];nlinarith only [fs,q,x,b,f,vol,Nat.sub_le u.branch.length j]
end Trial
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Trial.last_rep
#print axioms Paper7.WilliamsHierarchy.Trial.budget
