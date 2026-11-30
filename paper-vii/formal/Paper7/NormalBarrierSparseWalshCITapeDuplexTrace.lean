import Paper7.NormalBarrierSparseWalshCITapeDuplexRun
import Paper7.NativeDfsPolynomialFiles

/-! A compositional trace certificate for streaming algorithms. The
transition function sees only the current short encoded state and
the two bits of the current input cell. Explicit traces concatenate
without rereading either external file. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open CircuitLanguages CircuitLanguages.Preparation NativeDfsControl NativeDfsControl.Files ReductionLanguages
structure Effect (S:Type) where
  print:Option Bool
  consume:Bool
  done_:Bool
  state:S
structure Program (S:Type) where
  entry_:S
  code:S→Word
  blank:code entry_=[]
  tick:S→Bool→Bool→Effect S
structure Query (S:Type) where
  state:S
  live:Bool
  bit:Bool
  previous:Bool
  last:Bool
def Query.input (p:Program S) (q:Query S):=true::q.live::q.bit::q.previous::q.last::p.code q.state
def Effect.signal (p:Program S) (s:Effect S):Signal:=
  ⟨s.print.isSome,s.print.getD false,s.consume,s.done_,p.code s.state⟩
def Query.result (p:Program S) (q:Query S):=true::((p.tick q.state q.live q.bit).signal p).body
def Realized (p:Program S):=Computes (Query.input p) (Query.result p)

structure Cursor (S:Type) where
  state:S
  emitted:Bool
  bit:Bool
  consumed:Bool
  done_:Bool
  pos:ℤ
  out:Word
def Cursor.signal (p:Program S) (s:Cursor S):Signal:=⟨s.emitted,s.bit,s.consumed,s.done_,p.code s.state⟩
def start (p:Program S):Cursor S:=⟨p.entry_,false,false,false,false,0,[]⟩
def Cursor.query (x:Word) (s:Cursor S):Query S:=⟨s.state,media x s.pos 1,media x s.pos 0,s.consumed,s.done_⟩
def next (p:Program S) (x:Word) (s:Cursor S):Cursor S:=
  let a:=p.tick s.state (media x s.pos 1) (media x s.pos 0)
  ⟨a.state,a.print.isSome,a.print.getD false,a.consume,a.done_,s.pos+advance a.consume,
    sent a.print.isSome (a.print.getD false) s.out⟩
def steps (p:Program S) (x:Word) (s:Cursor S):ℕ→Cursor S
  | 0=>s
  | n+1=>next p x (steps p x s n)
theorem first_step (p:Program S) (x:Word) (s:Cursor S) (n:ℕ):
    steps p x (next p x s) n=steps p x s (n+1) := by
  induction n with | zero=>rfl | succ n ih=>exact congrArg (next p x) ih

inductive Path (p:Program S) (x:Word) (L:ℕ):Cursor S→Cursor S→ℕ→Prop
  | nil (a):Path p x L a a 0
  | more {a b n}:a.done_=false→(p.code a.state).length≤L→
      Path p x L (next p x a) b n→Path p x L a b (n+1)
theorem Path.single (p:Program S) (x:Word) (L:ℕ) (a:Cursor S) (live:a.done_=false) (small:(p.code a.state).length≤L):
    Path p x L a (next p x a) 1:=.more live small (.nil _)
theorem Path.chain {p:Program S} {x:Word} {L:ℕ} {a b c:Cursor S} {n m:ℕ} (u:Path p x L a b n) (v:Path p x L b c m):
    Path p x L a c (n+m) := by
  induction u with
  | nil=>simpa using v
  | more live small _ ih=>simpa only [Nat.succ_add] using Path.more live small (ih v)
theorem Path.checked {p:Program S} {x:Word} {L:ℕ} {a b:Cursor S} {n:ℕ} (u:Path p x L a b n):
    steps p x a n=b ∧ ∀j<n,(steps p x a j).done_=false ∧ (p.code (steps p x a j).state).length≤L := by
  induction u with
  | nil=>exact ⟨rfl,by omega⟩
  | more live small _ ih=>
    refine ⟨(first_step ..).symm.trans ih.1,?_⟩
    intro j h;cases j with | zero=>exact ⟨live,small⟩ | succ j=>rw [←first_step];exact ih.2 _ (by omega)

theorem physical (p:Program S) (real:Realized p):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(x:Word) (n L:ℕ) (b:Cursor S),Path p x L (start p) b n→
      b.done_=true→(p.code b.state).length≤L→
      ∃u≤22+n*(A*(L+1)^e)+n+2,FileCall.Returns D o (Fields.word x) (Fields.word b.out) u u := by
  obtain ⟨E,h,K,k,local_⟩:=real
  let tariff:=fun L=>116*(L+5)+28*(K*(L+6)^k)+32
  have poly:PolyBound tariff:=by dsimp only [tariff];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨device E h,port E h,A,e,?_⟩;intro x n L b witness halt fit
  let r:=steps p x (start p)
  let s:=fun j=>(r j).signal p
  have cert:=witness.checked
  have end_:r n=b:=cert.1
  have nz:0<n:=by
    by_contra! h
    have eq_:n=0:=by omega
    rw [eq_] at end_
    have no:(r 0).done_=false:=rfl
    rw [end_,halt] at no;contradiction
  have at₀:s 0=empty:=by simp only [s,r,steps,start,Cursor.signal,p.blank,empty]
  have tracks (j:ℕ):position s j=(r j).pos ∧ text_ s j=(r j).out:=by
    induction j with | zero=>exact ⟨rfl,rfl⟩ | succ j ih=>simp only [position,text_,ih.1,ih.2];exact ⟨rfl,rfl⟩
  have box_ (j:ℕ) (hj:j≤n):(s j).state.length≤L:=by
    change (p.code (r j).state).length≤L
    rcases hj.lt_or_eq with l|rfl
    · exact (cert.2 _ l).2
    · simpa only [end_] using fit
  have stop (j:ℕ) (_:0<j) (hj:j≤n):(s j).stop=true ↔ j=n:=by
    change (r j).done_=true ↔ j=n
    rcases hj.lt_or_eq with l|rfl
    · have no:(r j).done_=false:=(cert.2 _ l).1
      constructor
      · intro yes;rw [no] at yes;contradiction
      · intro eq_;exact (l.ne eq_).elim
    · rw [end_,halt];simp
  have each (j:ℕ) (hj:j<n):∃t≤K*(L+6)^k,∃W,FileCall.Returns E h
      (Fields.word (true::(s j).ask x (position s j))) (Fields.word (true::(s (j+1)).body)) t W:=by
    let q:Query S:=(r j).query x
    obtain ⟨v,cv,run_⟩:=local_ q
    have wid:(q.input p).length+1≤L+6:=by
      simp only [Query.input,List.length_cons];exact Nat.add_le_add_right (cert.2 _ hj).2 6
    rw [(tracks j).1]
    exact ⟨v,cv.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left wid k)),_,run_⟩
  obtain ⟨u,cu,run_⟩:=run_all E h x n L (K*(L+6)^k) s nz at₀ box_ stop each
  rw [(tracks n).2,end_] at run_
  have higher:=Nat.mul_le_mul_left n (pay L)
  change n*(116*(L+5)+28*(K*(L+6)^k)+32)≤_ at higher
  exact ⟨u,by omega,run_⟩

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.physical

